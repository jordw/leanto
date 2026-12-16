import Lean
import Leanto.Article
import Leanto.IR
import Leanto.TailLoop
import Leanto.Backend.Common
import Leanto.Backend.RubyConsts
import Leanto.Backend.RubyAst

/-!
# Ruby backend

Prints Core IR as Ruby over native values (docs/design.md §3.3), mirroring the
TypeScript printer: structures are `Data.define` classes built with keywords,
enum-like inductives are symbols, other inductives are a module holding one
`Data` class per constructor, `Option` is `nil`, `Except` is
`Leanto::Rt::Ok`/`Err`, `Prod` is a two-element `Array`, `List`/`Array` are
`Array`s, every integer type is `Integer`. One `.rb` file per Lean module
(snake_case path, `require_relative` between them), plus `runtime.rb` at the
output root.

Ruby specifics the printer has to respect:
- `return` inside a block returns from the enclosing method, so only a
  single-expression lambda is printed as a block (`xs.map { |x| … }`);
  anything else is a lambda passed with `&`.
- A `while` body is not a scope: a lambda created in it that captures a local
  of the body would see later iterations' values. Such loops are printed as
  `loop do … end` instead, whose block gives each iteration fresh locals.
- Operator precedence differs from JavaScript (bitwise binds tighter than
  comparison; `==` is non-associative): see `binOps`.
-/

namespace Leanto.Backend.Ruby

open Lean (Name)
open Leanto.IR
open Leanto.Backend.Common (snake constName mask)

def runtimeSource : String := include_str "../../runtime/rb/lib/leanto/runtime.rb"

/-- The runtime without its API JSON helpers (the text before the marker
`# @api-json:`, runtime/rb/lib/leanto/runtime.rb): what every tree gets, so the
canonical output is unchanged. `--json api` writes `runtimeSource`. -/
def runtimeCanonical : String := (runtimeSource.splitOn "# @api-json:").headD runtimeSource

/-! ## Names -/

def keywords : List String := [
  "BEGIN", "END", "alias", "and", "begin", "break", "case", "class", "def", "defined", "do",
  "else", "elsif", "end", "ensure", "false", "for", "if", "in", "module", "next", "nil", "not",
  "or", "redo", "rescue", "retry", "return", "self", "super", "then", "true", "undef", "unless",
  "until", "when", "while", "yield", "__FILE__", "__LINE__", "__method__", "__ENCODING__"]

/-- Public methods of `Object` and `Data` instances: a `Data` member must not
replace them. -/
def dataMethods : List String := [
  "hash", "with", "members", "to_h", "inspect", "to_s", "class", "then", "tap", "dup", "clone",
  "freeze", "frozen", "display", "send", "public_send", "method", "methods", "object_id",
  "itself", "extend", "instance_variables", "instance_variable_get", "instance_variable_set",
  "eql", "equal", "deconstruct", "deconstruct_keys", "initialize", "initialize_copy", "is_a",
  "kind_of", "instance_of", "respond_to", "singleton_class", "define_singleton_method",
  "enum_for", "to_enum", "yield_self", "instance_eval", "instance_exec", "__send__", "__id__",
  "nil", "public_methods", "singleton_methods",
  -- what `Leanto::Rt.guard` gives a class that checks host-built values
  "lean_with", "lean_checked"]

/-- Methods of `Module`, and `Kernel` methods generated code or Ruby itself
calls on a module: a generated module function must not replace them. -/
def moduleMethods : List String := dataMethods ++ [
  "name", "include", "prepend", "define_method", "instance_method", "const_get", "const_set",
  "const_defined", "constants", "ancestors", "module_function", "private", "public",
  "protected", "private_constant", "attr", "attr_reader", "attr_writer", "attr_accessor",
  "module_eval", "class_eval", "refine", "using", "autoload", "new", "allocate",
  "require", "require_relative", "raise", "loop", "lambda", "proc", "puts", "print", "p",
  "format", "sprintf", "binding", "catch", "throw", "block_given",
  -- hooks Ruby itself calls on a module (`singleton_method_added` runs for
  -- every later `def`), and module methods the generated file calls
  "method_missing", "respond_to_missing", "const_missing", "const_added", "method_added",
  "method_removed", "method_undefined", "singleton_method_added", "singleton_method_removed",
  "singleton_method_undefined", "private_class_method", "public_class_method", "included",
  "extended", "prepended", "inherited", "instance_methods", "ruby2_keywords", "module_function",
  "remove_method", "undef_method", "alias_method", "private_instance_methods", "freeze"]

/-- A local variable. -/
def localId (n : String) : String :=
  let s := snake n
  if keywords.contains s then s ++ "_" else s

/-- A `Data` member. A keyword stays as it is (`Data.define(:end)`:
`b.end`, `new(end: 1)` and `with(end: 1)` are all Ruby), unless it is also
a method every object has (`class`, `then`, `nil?`). -/
def member (n : String) : String :=
  let s := snake n
  if dataMethods.contains s then s ++ "_" else s

/-- A member read inside its own class's methods: `self.end` for a keyword. -/
def selfMember (n : String) : String :=
  let m := member n
  if keywords.contains m then s!"self.{m}" else m

/-- A module function. -/
def methodName (n : String) : String :=
  let s := snake n
  -- `nil?`, `respond_to_missing?`: the name without its `?` or `!` is the
  -- one checked (`moduleMethods` lists them so), the `_` goes before it
  let (base, suf) := if s.length > 1 && (s.endsWith "?" || s.endsWith "!") then
      ((s.dropEnd 1).toString, (s.takeEnd 1).toString) else (s, "")
  if keywords.contains base || moduleMethods.contains base then base ++ "_" ++ suf else s

/-- Where the generated modules go. -/
structure Layout where
  /-- The Ruby module of the IR module `Lean` (what the code uses from Lean's
  library): under the module generated (`leanto gen Billing`:
  `Billing::LeanLib`), so that two generated trees loaded in one process
  never share it. -/
  lib : Name := `Lean
  /-- Modules every generated module is nested in (`--rb-namespace`). -/
  ns : List String := []
  /-- The submodule of each module holding the functions host code does
  not call (`LeanImpl`, numbered past a constant of that name). -/
  impls : Std.HashMap Name String := {}

/-- The submodule of `m` holding the functions host code does not call. -/
def Layout.impl (l : Layout) (m : Name) : String := l.impls.getD m "LeanImpl"

/-- The Lean module whose Ruby module and file a module gets. -/
def Layout.source (l : Layout) (m : Name) : Name := if m == `Lean then l.lib else m

/-- The Ruby modules of a Lean module, outermost first
(`Examples.Billing` → `Examples`, `Billing`). -/
def Layout.consts (l : Layout) (m : Name) : List String :=
  l.ns ++ (l.source m).components.map (constName ·.toString)

/-- The Ruby module of a Lean module (`Examples.Billing` → `Examples::Billing`). -/
def Layout.moduleConst (l : Layout) (m : Name) : String := "::".intercalate (l.consts m)

/-- The file of a Lean module, relative to the output root. -/
def Layout.modulePath (l : Layout) (m : Name) : String :=
  "/".intercalate ((l.source m).components.map (snake ∘ Common.sanitize ∘ (·.toString))) ++ ".rb"

/-- `toPath` (a file under the output root) relative to the file `fromPath`. -/
def relRequire (fromPath : String) (toPath : String) : String :=
  let depth := (fromPath.splitOn "/").length - 1
  let p := String.ofList (toPath.toList.take (toPath.length - 3))
  String.join (List.replicate depth "../") ++ p

/-- The name of a function before `methodName` and numbering: as TypeScript
names it, except that a final `?` or `!` stays (Ruby has `valid?` and
`get!`), and `'` is `_prime` (`get'` → `get_prime`), so that `get`,
`get?`, `get!`, `get'` and `get_` are five different Ruby names. -/
def fnIdent (mod n : Name) : String :=
  -- `Prime`, which `snake` makes `_prime`, survives where a specialisation's
  -- name keeps only letters and digits (`List.forIn'.loop._at_…`)
  let rec prime : Name → Name
    | .str p s => .str (prime p) (s.replace "'" "Prime")
    | .num p k => .num (prime p) k
    | .anonymous => .anonymous
  let mod := prime mod
  match prime n with
  | .str p s =>
    if s.length > 1 && (s.endsWith "?" || s.endsWith "!") then
      Common.declIdent mod (.str p (s.dropEnd 1).toString) ++ (s.takeEnd 1).toString
    else Common.declIdent mod (.str p s)
  | n => Common.declIdent mod n

/-- Whether a function's Ruby name reads back as its Lean name: `countBelow`
(`count_below`), `get_`, `valid?`; not `CountBelow`. -/
def canonicalFn (mod n : Name) : Bool :=
  let id := fnIdent mod n
  id == methodName id || (id.front.isLower && !id.contains '_')

/-- The order in which a module's functions get their Ruby names, a clash
(`countBelow`, `CountBelow` and `count_below` are all `count_below`) being
numbered in it: exported (`@[leanto]`) functions first, a canonical name
(`canonicalFn`) before the others, then by Lean name. Not the declaration
order, so that adding a function to a library never takes the name of an
exported one, except a canonical one taking it from a non-canonical one
(which `leanto gen` warns about: `fnClashes`). -/
def fnOrder (m : Module) : List Name :=
  let key (f : FnDecl) : Nat × String := (if canonicalFn m.name f.name then 0 else 1, f.name.toString)
  let lt (a b : FnDecl) : Bool := let (x, y) := (key a, key b); x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)
  let ex := (m.fns.filter (·.exported)).toArray.qsort lt |>.toList
  (ex ++ m.fns.filter (!·.exported)).map (·.name)

/-- A Lean name as a Ruby method name, as written (`CountBelow`), when it
is one Ruby allows and generated code does not use. -/
def verbatim (id : String) : Option String :=
  let (base, suf) := if id.length > 1 && (id.endsWith "?" || id.endsWith "!") then
      ((id.dropEnd 1).toString, (id.takeEnd 1).toString) else (id, "")
  match base.toList with
  | c :: rest =>
    if c.isAlpha && rest.all (fun c => c.isAlphanum || c == '_') && !keywords.contains base &&
        !moduleMethods.contains (snake base) then some (base ++ suf) else none
  | [] => none

/-- The Ruby method names of a module's functions, and the functions
numbered for want of another name. In `fnOrder`, each takes its snake-case
name (`countBelow` → `count_below`); when that is taken, an exported
function's name as written in Lean (`CountBelow`), so that the name is
stable and says which function it is; only when that is taken too (or not
a Ruby name), and for every function host code does not call, a number
(`count_below_2`). -/
def fnIdents (m : Module) : Std.HashMap Name String × List Name := Id.run do
  let order := fnOrder m
  let all : Std.HashSet String := order.foldl (fun s n => s.insert (methodName (fnIdent m.name n))) {}
  let exported : Std.HashSet Name := m.fns.foldl (fun s f => if f.exported then s.insert f.name else s) {}
  let mut out : Std.HashMap Name String := {}
  let mut used : Std.HashSet String := {}
  let mut numbered : List Name := []
  for n in order do
    if out.contains n then continue
    let id := fnIdent m.name n
    let base := methodName id
    let mut r := base
    if used.contains base then
      -- only a function host code calls keeps its Lean spelling: a private
      -- helper (a specialisation, a loop) is numbered, so that every name
      -- in a backtrace is snake_case
      r := match verbatim id with
        | some v => if exported.contains n && !used.contains v && !all.contains v then v else ""
        | none => ""
      if r == "" then
        numbered := numbered ++ [n]
        -- `count_below_2`, but never another function's own name
        let (stem, suf) := if id.length > 1 && (id.endsWith "?" || id.endsWith "!") then
            ((id.dropEnd 1).toString, (id.takeEnd 1).toString) else (id, "")
        let num (k : Nat) : String := methodName s!"{stem}{k}{suf}"
        let mut k := 2
        while used.contains (num k) || all.contains (num k) do k := k + 1
        r := num k
    used := used.insert r
    out := out.insert n r
  return (out, numbered)

/-- RuboCop's configuration for the generated tree, written at its root.
RuboCop reads the `.rubocop.yml` nearest to each file it checks, so this
one, not the host project's, applies to the generated code: no cop is
enabled there (the generated code is checked by `ruby -w`, RBS and
leanto's tests, and fixed in leanto, not by hand). Its own Ruby version,
since it does not inherit the host's and RuboCop parses by it (as 2.7
otherwise, reporting `Lint/Syntax` on Ruby 3's syntax). docs/ruby.md,
"RuboCop and Steep". -/
def rubocopConfig : String :=
  "# @generated by leanto. Do not edit.\n" ++
  "# RuboCop applies the .rubocop.yml nearest to a file, so this one covers the\n" ++
  "# code leanto generated here: no cop runs on it (docs/ruby.md, \"RuboCop and Steep\").\n" ++
  "AllCops:\n  TargetRubyVersion: 3.2\n  DisabledByDefault: true\n"

/-- Exported functions numbered for want of another Ruby name
(`fnIdents`): a warning for each. -/
def fnClashes (mods : Array Module) : List String := Id.run do
  let mut out := []
  for m in mods do
    let (ids, numbered) := fnIdents m
    for n in numbered do
      unless m.fns.any (fun f => f.name == n && f.exported) do continue
      out := out ++ [s!"warning: `{n}` of module `{m.name}` is the Ruby method `{ids.getD n ""}`: its own name is another function's; renaming it in Lean gives it its own"]
  return out

/-! ## Printer state -/

structure Symbol where
  module : Name
  ident : String
  isType : Bool
  /-- A function body in the module's `LeanImpl` (`Layout.impl`), which
  generated code calls (every function but Lean's library helpers): the
  module's own methods are the public ones host code calls. -/
  inner : Bool := false

structure Ctx where
  module : Name
  layout : Layout := {}
  ind : Nat := 0
  symbols : Std.HashMap Name Symbol
  types : Std.HashMap Name TypeDecl
  /-- `Data` or `::Data` (inside `module Init::Data`, `Data` is not the class). -/
  dataConst : String := "Data"
  /-- Codec expressions of the type parameters of the codec being printed. -/
  codecVars : List (String × String) := []
  /-- The module: the invariants its decoders check. -/
  mod : Module := default
  /-- Printing a function of the module's `LeanImpl`. -/
  inner : Bool := false
  /-- The structures and constructors (`"<type>/<ctor>"`, `""` for a
  structure) whose classes check what host code builds (`guarded`):
  generated code builds them with `lean_new`. -/
  guards : Std.HashSet String := {}
  /-- The API JSON encoding (docs/proposals/api-json.md): the codecs written
  here are the `<t>_api_codec`s, with the API leaves and containers. -/
  api : Bool := false
  /-- How each IR local of the function being built is written, before `localId`
  (`FnDecl.uniqueLocals`'s renaming): the tree keeps the IR's names. -/
  ren : Std.HashMap String String := {}
  /-- The user types whose values have another form inside generated code (a field holds
  a list or an option, directly or through another such type: `convTypes`): generated
  code uses a twin class of each, in the module's `LeanImpl`. -/
  conv : Std.HashSet Name := {}
  /-- Each function's parameter and result types (a call binds its arguments at them). -/
  sigs : Std.HashMap Name (List Ty × Ty) := {}

structure St where
  requires : Std.HashSet Name := {}
  usesRt : Bool := false
  /-- Types of the locals of the function being printed (for record updates). -/
  locals : Std.HashMap String Ty := {}
  /-- The compound field codecs of the codec being printed, each built once
  into a local (`fc1`), by expression. -/
  fieldCodecs : List (String × String) := []
  /-- Why a body could not be built as a tree (`refuse`), located by `fnDecl`. -/
  errors : Array String := #[]
  /-- The trees of the functions built (RubyCheck.lean checks them). -/
  trees : Array Ast.RFn := #[]
  /-- The conversion helpers of the module (`convHelper`): key, name, and definition. -/
  helpers : Array (String × String × String) := #[]
  /-- The locals of the function being built whose kind (array or list) its type does not
  say (`looseLocals`). -/
  loose : Std.HashSet String := {}
  /-- The result type of the function or lambda being built (a `return` binds at it). -/
  ret : Option Ty := none

abbrev PM := ReaderT Ctx (StateM St)

/-- The Ruby module holding symbol `s`: `::Billing::Invoice`, or its
`LeanImpl` for a function host code does not call. -/
def symbolHome (s : Symbol) : PM String := do
  let ctx ← read
  if s.module != ctx.module then
    modify fun st => { st with requires := st.requires.insert s.module }
  -- absolute: a constant of the current module or of one around it (a Lean
  -- type `Fixtures`, a module `X.Fixtures`) must not shadow it
  let base := s!"::{ctx.layout.moduleConst s.module}"
  return if s.inner then s!"{base}::{ctx.layout.impl s.module}" else base

def useSymbol (n : Name) : PM String := do
  let ctx ← read
  match ctx.symbols[n]? with
  | some s =>
    if s.module != ctx.module || (!s.isType && s.inner != ctx.inner) then
      return s!"{← symbolHome s}{if s.isType then "::" else "."}{s.ident}"
    return s.ident
  | none => return methodName (Common.declIdent ctx.module n)

/-- A call of function `n` from anywhere (an instance method of a `Data`
class too): `::M.f(` or `::M::LeanImpl.f(`, to be followed by `args)`. -/
def fnRef (n : Name) : PM String := do
  let ctx ← read
  match ctx.symbols[n]? with
  | some s => return s!"{← symbolHome s}.{s.ident}("
  | none => return s!"{methodName (Common.declIdent ctx.module n)}("

def rt (f : String) : PM String := do
  modify fun st => { st with usesRt := true }
  return s!"::Leanto::Rt.{f}"

def rtConst (c : String) : PM String := do
  modify fun st => { st with usesRt := true }
  return s!"::Leanto::Rt::{c}"

/-- The IEEE-754 bits as `0x…` (16 hex digits). -/
def bitsHex (b : UInt64) : String := Leanto.IR.hex16 b.toNat

def addLocal (n : String) (t : Ty) : PM Unit :=
  modify fun st => { st with locals := st.locals.insert n t }

def ctorConst (c : String) : String := constName c

/-! ## Expressions -/

/-- A double-quoted literal; `#` is escaped so it never starts interpolation. -/
def strLit (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    out := out ++ match c with
      | '"' => "\\\""
      | '\\' => "\\\\"
      | '#' => "\\#"
      | '\n' => "\\n"
      | '\t' => "\\t"
      | '\r' => "\\r"
      | c => if c.toNat < 32 || c.toNat == 127 then
          s!"\\u\{{String.ofList (Nat.toDigits 16 c.toNat)}}" else c.toString
  return out ++ "\""

/- Ruby precedence, tightest first: atom 20, call 19, `!`/`~` 17, unary `-`
16, `* / %` 15, `+ -` 14, `<< >>` 13, `&` 12, `| ^` 11, `< <= > >=` 10,
`== !=` 9, `&&` 8, `||` 7, `?:` 5. Bitwise and shift operands are always
parenthesised unless atomic (min 16), since few readers know these levels. -/

/-- (op, Ruby operator, precedence, non-associative). -/
def binOps : List (IR.Prim × String × Nat × Bool) := [
  (.nat_add, "+", 14, false), (.nat_mul, "*", 15, false), (.string_append, "+", 14, false),
  (.nat_eq, "==", 9, true), (.string_eq, "==", 9, true), (.bool_eq, "==", 9, true),
  (.int_eq, "==", 9, true), (.char_eq, "==", 9, true), (.enum_eq, "==", 9, true),
  (.n53_eq, "==", 9, true), (.n53_lt, "<", 10, true), (.n53_le, "<=", 10, true),
  (.i53_eq, "==", 9, true), (.i53_lt, "<", 10, true), (.i53_le, "<=", 10, true),
  -- a `Char` is a string of one code point; Ruby compares strings by their
  -- UTF-8 bytes, which orders them by code point
  (.char_lt, "<", 10, true), (.char_le, "<=", 10, true), (.string_push, "+", 14, false),
  (.string_lt, "<", 10, true),
  (.nat_lt, "<", 10, true), (.nat_le, "<=", 10, true),
  (.int_add, "+", 14, false), (.int_sub, "-", 14, false), (.int_mul, "*", 15, false),
  (.int_lt, "<", 10, true), (.int_le, "<=", 10, true),
  ((IR.Prim.float .eq), "==", 9, true), ((IR.Prim.float .lt), "<", 10, true), ((IR.Prim.float .le), "<=", 10, true),
  (.bool_and, "&&", 8, false), (.bool_or, "||", 7, false),
  (.nat_shr, ">>", 13, true), (.nat_shl, "<<", 13, true)]

/-! ### Arrays and lists

The IR has one primitive for each operation on lists and arrays, which takes either
(`arrayOf`, `seqOf`: Leanto/IR/EvalPrim.lean) and keeps the kind of its sequence, and it
turns a list into an array (and back) where a value is bound at a type: a parameter, a
`let`, a `var`, a `return` (`Eval.coerce`); not an assignment or a constructor's field.
Generated code does the same (`coerceTo`), so where a local's kind is known, the tree
uses the kind's own forms (`xs.length`), and elsewhere the runtime's, which take either. -/

/-- Whether `e` is an array (`some true`) or a list (`some false`), where the builder
knows: a local bound at its type (`tys`, not one of the `loose`), and the primitives. -/
partial def kindIn (tys : Std.HashMap String Ty) (loose : Std.HashSet String) (sigs : Std.HashMap Name (List Ty × Ty)) :
    IR.Expr → Option Bool
  | .var x =>
    if loose.contains x then none else
    match tys[x]? with
    | some (.array _) => some true
    | some (.list _) => some false
    | _ => none
  | .call f _ =>
    match sigs[f]? with
    | some (_, .array _) => some true
    | some (_, .list _) => some false
    | _ => none
  | .prim op as =>
    let k := kindIn tys loose sigs
    match op, as with
    | .array_empty, _ | .array_push, _ | .array_set, _ | .array_modify, _ | .array_erase_idx_bang, _
    | .array_extract, _ | .array_filter, _ | .array_set_owned, _ => some true
    | .list_nil, _ | .list_range, _ | .list_replicate, _ | .list_zip, _ | .string_to_list, _
    | .string_split_on, _ | .map_keys, _ | .map_values, _ | .map_to_list, _
    | (IR.Prim.tmap .to_list), _ | (IR.Prim.tmap .keys), _ | (IR.Prim.tmap .values), _ => some false
    | .list_cons, [_, t] | .list_reverse, [t] | .list_take, [_, t] | .list_dropn, [_, t]
    | .list_map, [_, t] | .list_map_idx, [_, t] | .list_filter, [_, t] | .list_filter_map, [_, t]
    | .list_erase_idx, [t, _] | .list_zip_idx, [t, _] | .list_merge_sort, [t, _]
    | .list_zip_with, [_, t, _] | .array_own, [t] => k t
    | .list_append, [a, b] =>
      match k a, k b with
      | some true, some true => some true
      | some false, _ | _, some false => some false
      | _, _ => none
    | .array_to_list, [t] => (k t).map (!·)
    | _, _ => none
  | _ => none

/-- Every local `body` binds (parameters of its lambdas included) with its type, every
assignment, and the fields its matches bind. -/
partial def bindsOf : List Stmt → List (String × Ty) × List (String × IR.Expr) × List String
  | [] => ([], [], [])
  | s :: rest =>
    let (a, b, c) := bindsOf rest
    let (a', b', c') : List (String × Ty) × List (String × IR.Expr) × List String := match s with
      | .let_ n t e | .var_ n t e => let (x, y, z) := exprBinds e; ((n, t) :: x, y, z)
      | .declare n t => ([(n, t)], [], [])
      | .assign ts =>
        ts.foldl (fun (x, y, z) (n, e) => let (x', y', z') := exprBinds e; (x ++ x', (n, e) :: y ++ y', z ++ z')) ([], [], [])
      | .return_ e => exprBinds e
      | .loop b => bindsOf b
      | .if_ c t e =>
        let (x, y, z) := exprBinds c
        let (x1, y1, z1) := bindsOf t
        let (x2, y2, z2) := bindsOf e
        (x ++ x1 ++ x2, y ++ y1 ++ y2, z ++ z1 ++ z2)
      | .match_ d _ arms dflt =>
        let (x, y, z) := exprBinds d
        let (x1, y1, z1) := arms.foldl (fun (x, y, z) (.mk c bs b) =>
          let (x', y', z') := bindsOf b
          -- (the tail of a cons cell is a list: `cons` on an array gives an array)
          let ls := bs.filterMap fun (f, l) => if c == "cons" && f == "tail" then none else some l
          (x ++ x', y ++ y', z ++ ls ++ z')) ([], [], [])
        let (x2, y2, z2) := match dflt with
          | some b => bindsOf b
          | none => ([], [], [])
        (x ++ x1 ++ x2, y ++ y1 ++ y2, z ++ z1 ++ z2)
      | _ => ([], [], [])
    (a' ++ a, b' ++ b, c' ++ c)
where
  exprBinds : IR.Expr → List (String × Ty) × List (String × IR.Expr) × List String
    | .lambda ps _ body => let (x, y, z) := bindsOf body; (ps ++ x, y, z)
    | .prim _ as | .call _ as => as.foldl (fun (x, y, z) e => let (x', y', z') := exprBinds e; (x ++ x', y ++ y', z ++ z')) ([], [], [])
    | .apply f as => (f :: as).foldl (fun (x, y, z) e => let (x', y', z') := exprBinds e; (x ++ x', y ++ y', z ++ z')) ([], [], [])
    | .field e _ => exprBinds e
    | .construct _ _ fs => fs.foldl (fun (x, y, z) (_, e) => let (x', y', z') := exprBinds e; (x ++ x', y ++ y', z ++ z')) ([], [], [])
    | _ => ([], [], [])

/-- The locals of `f` whose type does not say their kind: the fields a match binds (a
constructor does not convert them), and a variable assigned a value of the other kind or
of a kind the builder does not know (an assignment does not convert). -/
def looseLocals (sigs : Std.HashMap Name (List Ty × Ty)) (f : FnDecl) : Std.HashSet String := Id.run do
  let (binds, assigns, fields) := bindsOf f.body
  let tys : Std.HashMap String Ty := (f.params ++ binds).foldl (fun m (n, t) => m.insert n t) {}
  let mut loose : Std.HashSet String := fields.foldl (·.insert ·) {}
  for _ in [0:assigns.length + 1] do
    let before := loose.size
    for (n, e) in assigns do
      let want : Option Bool := match tys[n]? with
        | some (.array _) => some true
        | some (.list _) => some false
        | _ => none
      if want.isSome && kindIn tys loose sigs e != want then loose := loose.insert n
    if loose.size == before then break
  return loose

partial def seqKind (e : IR.Expr) : PM (Option Bool) := do
  match e with
  -- a structure's field of a list or array type (a constructor binds it at the type)
  | .field (.var x) f =>
    if (← get).loose.contains x then return none
    match (← get).locals[x]? with
    | some (.named n _) =>
      match (← read).types[n]? with
      | some (.struct _ _ fs) =>
        return match ((fs.find? (·.name == f)).map (·.ty) : Option Ty) with
          | some (.array _) => some true
          | some (.list _) => some false
          | _ => none
      | _ => return none
    | _ => return none
  | _ => return kindIn (← get).locals (← get).loose (← read).sigs e

/-- The class generated code builds for type `n` (`::M::T`, or its twin `::M::LeanImpl::T`). -/
def typeRef (n : Name) : PM String := do
  if (← read).conv.contains n then
    if let some s := (← read).symbols[n]? then
      return s!"{← symbolHome { s with inner := true }}::{s.ident}"
  useSymbol n

def padOf (ind : Nat) : String := String.join (List.replicate ind "  ")

/-- Does a variable bound in this loop body appear inside a lambda in it? -/
def capturesLoopLocal (b : List Stmt) : Bool :=
  let bound := boundIn b
  let refs := lambdaRefsBlock false {} b
  refs.toList.any bound.contains

/-! ## The tree builder

`bE`, `bPrim`, `bStmt`, `bBlock` build the tree of a function body
(Leanto/Backend/RubyAst.lean) from the IR: the only path a body takes to text
(`Ast.blockText`). The tree is the IR with Ruby's spelling on (`Ast.chkFn` checks
it, Correctness/Target/Ruby/Check.lean proves the check sound); every choice of
spelling (a literal's form, a precedence, an implicit return, how a `match` is
written) is made here, and a form the tree cannot carry is refused with a reason
(`refuse`). -/

open Ast

/-- Record that the body cannot be written as a tree, and why. -/
def refuse (why : String) : PM RExpr := do
  modify fun st => { st with errors := st.errors.push why }
  return .lit .unit "?" 20

/-- How the IR local `n` is written: made unique for Ruby (`Ctx.ren`), escaped. -/
def idOf (n : String) : PM String := do
  return localId (((← read).ren).getD n n)

/-- The pieces of `head(a_i, a_j, …)`: the arguments at precedence 1, `head` ending in `(`. -/
def callPs (head : String) (is : List Nat) : List Piece :=
  [.s head] ++ (is.zipIdx.flatMap fun (i, k) => (if k == 0 then [] else [Piece.s ", "]) ++ [Piece.a i 1]) ++ [.s ")"]

/-- The pieces of `a_r.m`. -/
def propPs (r : Nat) (m : String) : List Piece := [.a r 19, .s s!".{m}"]

/-- The pieces of `a_r.m(a_i, …)`. -/
def methPs (r : Nat) (m : String) (is : List Nat) : List Piece :=
  [Piece.a r 19] ++ callPs s!".{m}(" is

/-- `((e + half) & m) - half` around pieces: a wrap to a signed width. -/
def sWrap (bits : Nat) (ps : List Piece) : List Piece :=
  let half := 2 ^ (bits - 1)
  [.s "((("] ++ ps ++ [.s s!") + {half}) & {mask bits}) - {half}"]

/-- `(e) & m` around pieces: a wrap to an unsigned width. -/
def uWrap (bits : Nat) (ps : List Piece) : List Piece :=
  [.s "("] ++ ps ++ [.s s!") & {mask bits}"]

mutual
/-- The tree of `e`. -/
partial def bE (e : IR.Expr) : PM RExpr := do
  match e with
  | .var n => return .var n (← idOf n)
  | .lit l@(.nat n) => return .lit l (toString n) 20
  | .lit l@(.str s) => return .lit l (strLit s) 20
  | .lit l@(.char c) => return .lit l (strLit (String.singleton c)) 20
  | .lit l@(.bool b) => return .lit l (toString b) 20
  | .lit .unit => return .lit .unit "nil" 20
  | .lit l@(.float b) => return .lit l s!"{← rt "f64_from_bits"}(0x{bitsHex b})" 20
  | .lit l@(.sint _ n) => return .lit l (toString n) 20
  | .call f as =>
    -- each argument bound at its parameter's type (`coerceTo`)
    match (← read).sigs[f]? with
    | some (ps, _) =>
      if ps.length == as.length then
        return .call f (← useSymbol f) (← (ps.zip as).mapM fun (t, a) => coerceTo t a)
      return .call f (← useSymbol f) (← bArgs as)
    | none => return .call f (← useSymbol f) (← bArgs as)
  | .apply f as => return .apply (← bE f) (← bArgs as)
  | .field e f => return .field (← bE e) f (member f)
  | .construct t c fs => do
    -- each field bound at its declared type (`coerceTo`; the IR's constructor does not
    -- convert, but a field's value is the same Lean value either way)
    let ftys : List Field := match (← read).types[t]? with
      | some (.struct _ _ fs) => fs
      | some (.union _ _ cs) => ((cs.find? (·.name == c)).map (·.fields)).getD []
      | _ => []
    let fields ← fs.mapM fun (n, v) => do
      match ftys.find? (·.name == n) with
      | some f => pure (RField.mk n (member n) (← coerceTo f.ty v))
      | none => pure (RField.mk n (member n) (← bE v))
    match (← read).types[t]? with
    | some (.enum ..) =>
      if !fs.isEmpty then refuse s!"a constructor of the enum {t} with fields"
      else return .construct t c (.sym (":" ++ localId c)) []
    | some (.union ..) =>
      let twin := (← read).conv.contains t
      let cls := s!"{← typeRef t}::{ctorConst c}"
      let new := if !twin && (← read).guards.contains s!"{t}/{c}" then "lean_new" else "new"
      return .construct t c (.new cls new) fields
    | _ =>
      let cls ← typeRef t
      let g := !(← read).conv.contains t && (← read).guards.contains s!"{t}/"
      let new := if g then "lean_new" else "new"
      let withM := if g then "lean_with" else "with"
      -- `{ x with f := v }` copies most fields of `x`: write `x.with(f: v)`
      let locals : Std.HashMap String Ty := (← get).locals
      let copiedOf (x : String) : List String := (fs.filter fun (n, e) =>
        match e with | .field (.var y) f => y == x && f == n | _ => false).map (·.1)
      let bases := (fs.filterMap fun (_, e) => match e with | .field (.var y) _ => some y | _ => none).eraseDups
      let bases := bases.filter fun x => match (locals.get? x : Option Ty) with
        | some (Ty.named n _) => n == t
        | _ => false
      let best := bases.foldl (init := none) fun best x =>
        let k := (copiedOf x).length
        match best with
        | some (_, kb) => if k > kb then some (x, k) else best
        | none => some (x, k)
      match best with
      | some (x, k) =>
        if k >= 2 && 2 * k >= fs.length then
          return .construct t c (.with x (← idOf x) withM (copiedOf x)) fields
        else return .construct t c (.new cls new) fields
      | none => return .construct t c (.new cls new) fields
  | .lambda ps r body => bLambda ps r body
  | .prim op as => bPrim op as

partial def bArgs (as : List IR.Expr) : PM (List RExpr) := as.mapM bE

/-- `e` where a value of type `want` is bound: the IR's evaluator turns a list into an array
there and back (`Eval.coerce`), and so does the tree, where the kind of `e` is not
`want`'s or not known ("Arrays and lists"). -/
partial def coerceTo (want : Ty) (e : IR.Expr) : PM RExpr := do
  let wantArr ← match want with
    | .array _ => pure true
    | .list _ => pure false
    | _ => return ← bE e
  match ← seqKind e with
  | some k =>
    if k == wantArr then bE e
    else return .coerce wantArr (← rt "array_to_list") (← bE e)
  | none => return .coerce wantArr (← rt (if wantArr then "as_array" else "as_list")) (← bE e)

/-- A lambda literal: its parameters as written (`_x` for one its body does not read). -/
partial def bLambda (ps : List (String × Ty)) (r : Ty) (body : List Stmt) : PM RExpr := do
  let used := countBlock none {} body
  let ids ← ps.mapM fun (n, t) => do
    addLocal n t
    let id ← idOf n
    return if used.contains n then id else "_" ++ id
  -- a parameter of a list or array type is bound at it (`Eval.coerce`)
  let mut pre : List RStmt := []
  for ((n, t), id) in ps.zip ids do
    if id.startsWith "_" then continue
    match t with
    | .array _ | .list _ =>
      let isArr := match t with | .array _ => true | _ => false
      let fn ← rt (if isArr then "as_array" else "as_list")
      pre := pre ++ [.assign [RAssign.mk n id (.coerce isArr fn (.var n id))]]
    | _ => pure ()
  let saved := (← get).ret
  modify fun st => { st with ret := some r }
  let b ← bBlock body true
  modify fun st => { st with ret := saved }
  return .lam ps r ids (pre ++ b)

/-- `uint<bits>_<op>`: `Integer` arithmetic masked to the width. -/
partial def bUint (op : IR.Prim) (as : List IR.Expr) : PM (Option RExpr) := do
  let rest := (op.name.drop 4).toString
  let some (bitsStr, name) := (match rest.splitOn "_" with
    | b :: n => some (b, "_".intercalate n)
    | _ => none) | return none
  let some bits := bitsStr.toNat? | return none
  let mk (ps : List Piece) (own : Nat) : PM (Option RExpr) := do
    return some (.prim op (.tmpl ps own) (← bArgs as))
  let bin (o : String) (p : Nat) : List Piece := [.a 0 p, .s s!" {o} ", .a 1 (p + 1)]
  let bit (o : String) : List Piece := [.a 0 16, .s s!" {o} ", .a 1 16]
  -- a shift amount modulo the width (folded for literals)
  let shiftBy : List Piece := match as with
    | [_, .lit (.nat k)] => [.s (toString (k % bits))]
    | _ => [.s "(", .a 1 16, .s s!" % {bits})"]
  match name, as with
  | "add", [_, _] => mk (uWrap bits (bin "+" 14)) 12
  | "sub", [_, _] => mk (uWrap bits (bin "-" 14)) 12
  | "mul", [_, _] => mk (uWrap bits (bin "*" 15)) 12
  | "div", [_, _] => mk (callPs s!"{← rt (IR.Prim.name .nat_div)}(" [0, 1]) 19
  | "mod", [_, _] => mk (callPs s!"{← rt (IR.Prim.name .nat_mod)}(" [0, 1]) 19
  | "and", [_, _] => mk (bit "&") 12
  | "or", [_, _] => mk (bit "|") 11
  | "xor", [_, _] => mk (bit "^") 11
  -- Lean shifts by the amount modulo the width
  | "shl", [_, _] => mk (uWrap bits ([.a 0 16, .s " << "] ++ shiftBy)) 12
  | "shr", [_, _] => mk ([.a 0 16, .s " >> "] ++ shiftBy) 13
  | "not", [_] => mk [.s "~", .a 0 17, .s s!" & {mask bits}"] 12
  | "eq", [_, _] => mk (bin "==" 10) 9
  | "lt", [_, _] => mk (bin "<" 11) 10
  | "le", [_, _] => mk (bin "<=" 11) 10
  | "to_nat", [_] => return some (.prim op (.pass 0) (← bArgs as))
  | "of_nat", [_] => mk [.a 0 16, .s s!" & {mask bits}"] 12
  | _, _ => return none

/-- `sint<bits>_<op>` and the inter-width / uint-to-sint conversions: `Integer`
arithmetic wrapped to the width (Ruby integers are arbitrary precision, so
wraparound and the `min / -1` division overflow are explicit). Ruby `Integer#/`
floors, so `/` truncates toward zero through `rt.sint_div` (and `%` matches:
`rt.sint_mod` keeps the dividend's sign). Shifts move by the amount modulo the
width; `to_nat` clamps negatives to 0; `of_nat`/`of_int` take the value modulo
the width. `uint<bits>_to_sint<bits>` (`of_uint`) reinterprets. -/
partial def bSint (op : IR.Prim) (as : List IR.Expr) : PM (Option RExpr) := do
  let some (bits, name) := Common.sintOpAny? op | return none
  let m := mask bits
  let mk (ps : List Piece) (own : Nat) : PM (Option RExpr) := do
    return some (.prim op (.tmpl ps own) (← bArgs as))
  let bin (o : String) (p : Nat) : List Piece := [.a 0 p, .s s!" {o} ", .a 1 (p + 1)]
  let w := sWrap bits
  let shiftBy : PM (List Piece) := match as with
    | [_, .lit (.sint _ k)] => return [.s (toString (k % (bits : Int)))]
    | _ => return [.s s!"{← rt "sint_shift"}(", .a 1 1, .s s!", {bits})"]
  match name, as with
  | "add", [_, _] => mk (w (bin "+" 14)) 12
  | "sub", [_, _] => mk (w (bin "-" 14)) 12
  | "mul", [_, _] => mk (w (bin "*" 15)) 12
  | "div", [_, _] => mk (w (callPs s!"{← rt "sint_div"}(" [0, 1])) 12
  | "mod", [_, _] => mk (w (callPs s!"{← rt "sint_mod"}(" [0, 1])) 12
  | "and", [_, _] => mk (w (bin "&" 12)) 12
  | "or", [_, _] => mk (w (bin "|" 11)) 12
  | "xor", [_, _] => mk (w (bin "^" 11)) 12
  | "shl", [_, _] => mk (w ([.a 0 16, .s " << "] ++ (← shiftBy))) 12
  | "shr", [_, _] => mk (w ([.a 0 16, .s " >> "] ++ (← shiftBy))) 12
  | "not", [_] => mk (w [.s "~", .a 0 17]) 12
  | "neg", [_] => mk (w [.neg 0 16]) 12
  | "abs", [_] => mk (w [.a 0 19, .s ".abs"]) 12
  | "pow", [_, _] => mk (w ([.s s!"{← rt "sint_pow"}({bits}, ", .a 0 1, .s ", ", .a 1 1, .s ")"])) 12
  | "eq", [_, _] => mk (bin "==" 10) 9
  | "lt", [_, _] => mk (bin "<" 11) 10
  | "le", [_, _] => mk (bin "<=" 11) 10
  | "to_nat", [_] => mk [.s "[0, ", .a 0 1, .s "].max"] 19
  | "to_int", [_] => return some (.prim op (.pass 0) (← bArgs as))
  | "to_uint", [_] => mk [.s "(", .a 0 1, .s s!") & {m}"] 12
  | "of_nat", [_] | "of_uint", [_] | "of_int", [_] => mk (w [.a 0 1]) 12
  | "of_bool", [_] => mk [.a 0 1, .s " ? 1 : 0"] 3
  | name', [_] =>
    if name'.startsWith "to_sint" then
      -- `sint<s>_to_sint<t>`: truncate to the target width `t` (in the name)
      let toBits := (name'.drop 7).toNat!
      let th2 := 2 ^ (toBits - 1)
      mk [.s "((", .a 0 1, .s s!" + {th2}) & {mask toBits}) - {th2}"] 12
    else return none
  | _, _ => return none

partial def bPrim (op : IR.Prim) (as : List IR.Expr) : PM RExpr := do
  let mk (ps : List Piece) (own : Nat) : PM RExpr := do return .prim op (.tmpl ps own) (← bArgs as)
  -- a runtime function taking the function argument `f` as its block
  let rfn (f : String) (extra : List Nat) (fi : Nat) : PM RExpr := do
    mk [.rfn (← rt f) extra fi] 19
  -- an array primitive whose sequence the builder does not know to be an array: the
  -- runtime's function, which takes a list too (the IR's `arrayOf`)
  let seqPos : Option Nat := match op with
    | .array_size | .array_push | .array_get | .array_own => some 0
    | _ => none
  if let some k := seqPos then
    if let some xs := as[k]? then
      if (← seqKind xs) != some true then
        match op, xs with
        | .array_own, .prim .list_nil _ | .array_own, .prim .list_cons _ => return ← bE xs
        | _, _ => return .prim op (.tmpl (callPs s!"{← rt op.name}(" (List.range as.length)) 19) (← bArgs as)
  let isList (e : IR.Expr) : PM Bool := do
    return (← seqKind e) == some false
  let isArr (e : IR.Expr) : PM Bool := do
    return (← seqKind e) == some true
  let none' ← rtConst "NONE"
  let litK : IR.Expr → Option Nat
    | .lit (.nat k) => some k
    | _ => none
  let pass (i : Nat) : PM RExpr := do return .prim op (.pass i) (← bArgs as)
  -- `::Leanto::Rt.f(a, b, …)`
  let call (f : String) (own : Nat := 19) : PM RExpr := do
    mk (callPs s!"{← rt f}(" (List.range as.length)) own
  let prop (m : String) : PM RExpr := mk (propPs 0 m) 19
  if let some (_, o, p, nonAssoc) := binOps.find? (·.1 == op) then
    if let [_, _] := as then
      let p' := if o == ">>" || o == "<<" then 16 else p
      let lp := if nonAssoc then p' + 1 else p'
      return ← mk [.a 0 (if o == ">>" || o == "<<" then 16 else lp), .s s!" {o} ", .a 1 (p' + 1)] p
  if op.name.startsWith "uint" then
    if let some r ← bUint op as then return r
  if let some r ← bSint op as then return r
  match op, as with
  | .bool_not, [.prim eq [_, _]] =>
    if eq == .nat_eq || eq == .string_eq || eq == .bool_eq || eq == .int_eq || eq == .char_eq
        || eq == .enum_eq then
      -- `a != b`: the negation and the equality as one operator
      mk [.aa 0 0 10, .s " != ", .aa 0 1 10] 9
    else mk [.s "!", .a 0 17] 17
  | .bool_not, [_] => mk [.s "!", .a 0 17] 17
  | .int_neg, [_] => mk [.neg 0 16] 16
  | (IR.Prim.float .neg), [_] => call (IR.Prim.name (IR.Prim.float .neg))
  | .int_of_nat, [_] => pass 0
  | .int_to_nat, [_] => call (IR.Prim.name .int_to_nat)
  | .int_nat_abs, [_] => prop "abs"
  -- `**` binds tighter than unary minus; bitwise operands are parenthesised
  | .nat_pow, [_, _] => mk [.a 0 19, .s " ** ", .a 1 18] 18
  | .nat_land, [_, _] => mk [.a 0 16, .s " & ", .a 1 16] 12
  | .nat_lor, [_, _] => mk [.a 0 16, .s " | ", .a 1 16] 11
  | .nat_xor, [_, _] => mk [.a 0 16, .s " ^ ", .a 1 16] 11
  | .string_length, [_] => prop "length"
  | .char_to_nat, [_] | .char_val, [_] => prop "ord"
  | .string_to_list, [_] => mk [.s s!"{← rt "list_of_array"}(", .a 0 19, .s ".chars)"] 19
  | .string_to_utf8, [_] => prop "bytes"
  | .string_of_list, [_] => mk [.s s!"{← rt "seq_a"}(", .a 0 1, .s ").join"] 19
  | .string_singleton, [_] => pass 0
  -- Lists are cons cells ending in nil, inside generated code (runtime.rb, `Cons`)
  | .list_nil, [] => mk [.s "nil"] 20
  | .list_cons, [_, _] => return .prim op (.consLit (← rt "cons") (← rt "list") (← rt "list_to")) (← bArgs as)
  | .list_length, [_] => call "list_length"
  | .array_size, [_] => prop "length"
  | .list_is_empty, [xs] => if ← isList xs then prop "nil?" else call "list_is_empty"
  | .list_reverse, [_] => call "list_reverse"
  | .list_append, [_, _] | .list_append_owned, [_, _] => call "list_append"
  | .list_rev_own, [_] | .list_unrev, [_] => call "list_reverse"
  | .list_head, [_] => call "list_head"
  | .list_last, [_] => call "list_last"
  | .list_head_d, [_, _] => call "list_head_d"
  | .list_get_bang, [_, _, _] => call "list_get_bang"
  | .list_take, [_, _] => call "list_take"
  | .list_dropn, [_, _] => call "list_dropn"
  | .list_zip, [_, _] => call "list_zip"
  | .list_zip_idx, [_, _] => call "list_zip_idx"
  | .list_erase_idx, [_, _] => call "list_erase_idx"
  | .list_contains, [_, _] => call "list_contains"
  | .list_elem, [_, _] => mk (callPs s!"{← rt "list_contains"}(" [1, 0]) 19
  | .list_sum, [_] => call "list_sum"
  | .list_range, [_] => call "list_range"
  | .list_replicate, [_, _] => call "list_replicate"
  | .list_merge_sort, [_, _] => call "list_merge_sort"
  | .list_map, [_, _] => rfn "list_map" [1] 0
  | .list_map_idx, [_, _] => rfn "list_map_idx" [1] 0
  | .list_filter, [_, _] => rfn "list_filter" [1] 0
  | .list_filter_map, [_, _] => rfn "list_filter_map" [1] 0
  | .list_foldl, [_, _, _] => rfn "list_foldl" [1, 2] 0
  | .list_foldr, [_, _, _] => rfn "list_foldr" [1, 2] 0
  | .list_all, [_, _] => rfn "list_all" [0] 1
  | .list_any, [_, _] => rfn "list_any" [0] 1
  | .list_find, [_, _] => rfn "list_find" [1] 0
  | .list_partition, [_, _] => rfn "list_partition" [1] 0
  | .list_zip_with, [_, _, _] => rfn "list_zip_with" [1, 2] 0
  -- `List.toArray`/`Array.toList` (one primitive: `seqKinds`); of a list literal, the
  -- array literal
  | .array_to_list, [l] =>
    let rec nilChain : IR.Expr → Bool
      | .prim .list_cons [_, t] => nilChain t
      | .prim .list_nil [] => true
      | _ => false
    if nilChain l then return .prim op .arrOfList (← bArgs as)
    call "array_to_list"
  | .array_to_list_aux, [_, _] => call "array_to_list_aux"
  | .array_empty, _ => mk [.s "[]"] 20
  | .array_push, [_, _] => return .prim op .pushLit (← bArgs as)
  | .array_get, [_, _] => mk [.a 0 19, .s "[", .a 1 0, .s "]"] 19
  -- the cursors of a loop (`IR.cursorize`): an index over an array, the list itself
  -- from the position on over a list (Leanto/IR/ListCursors.lean)
  | .index_zero, [] => mk [.s "0"] 20
  | .index_add, [_, _] => mk [.a 0 14, .s " + ", .a 1 15] 14
  | .index_lt, [_, _] => mk [.a 0 11, .s " < ", .a 1 11] 10
  | .list_done, [xs, i] =>
    if ← isArr xs then mk [.a 1 11, .s " >= ", .a 0 19, .s ".length"] 10
    else if (← isList xs) && litK i == some 0 then prop "nil?"
    else call "list_done"
  | .list_at, [xs, i] =>
    if ← isArr xs then mk [.a 0 19, .s "[", .a 1 0, .s "]"] 19
    else if (← isList xs) && litK i == some 0 then prop "head"
    else call "list_at"
  | .list_drop, [xs, i] =>
    if ← isArr xs then mk (methPs 0 "drop" [1]) 19
    else if (← isList xs) && litK i == some 1 then prop "tail"
    else call "list_drop"
  -- Options are `NONE` and `Some.new(v)`, at every type (runtime.rb, `NONE`)
  | .option_none, [] => mk [.s none'] 20
  | .option_some, [_] => mk [.s s!"{← rtConst "Some"}.new(", .a 0 1, .s ")"] 19
  | .option_get_d, [.var _, _] => mk [.a 0 19, .s s!".equal?({none'}) ? ", .a 1 6, .s " : ", .a 0 19, .s ".value"] 5
  | .option_get_d, [_, _] => call "option_get_d"
  | .option_is_some, [_] => mk [.s "!", .a 0 19, .s s!".equal?({none'})"] 17
  | .option_is_none, [_] => mk [.a 0 19, .s s!".equal?({none'})"] 19
  | .option_map, [_, _] => rfn "option_map" [1] 0
  | .nat_repr, [_] | .int_repr, [_] => prop "to_s"
  | .string_intercalate, [_, _] => mk [.s s!"{← rt "seq_a"}(", .a 1 1, .s ").join(", .a 0 1, .s ")"] 19
  | .prod_mk, [_, _] => mk [.s "[", .a 0 1, .s ", ", .a 1 1, .s "]"] 20
  | .prod_fst, [_] => mk [.a 0 19, .s "[0]"] 19
  | .prod_snd, [_] => mk [.a 0 19, .s "[1]"] 19
  | .except_ok, [_] => mk [.s s!"{← rtConst "Ok"}.new(", .a 0 1, .s ")"] 19
  | .except_error, [_] => mk [.s s!"{← rtConst "Err"}.new(", .a 0 1, .s ")"] 19
  | .n53_add, [_, _] => call "add_n53" 20
  | .n53_sub, [_, _] => call "sub_n53" 20
  | .n53_mul, [_, _] => call "mul_n53" 20
  | .n53_div, [_, _] => call "div_n53" 20
  | .n53_mod, [_, _] => call "mod_n53" 20
  | .i53_add, [_, _] => call "add_i53" 20
  | .i53_sub, [_, _] => call "sub_i53" 20
  | .i53_mul, [_, _] => call "mul_i53" 20
  | .i53_div, [_, _] => call "div_i53" 20
  | .i53_mod, [_, _] => call "mod_i53" 20
  | .n53_lit, [.lit (.nat k)] | .i53_lit, [.lit (.nat k)] => mk [.s (toString k)] 20
  | .n53_of_nat, [_] => call "n53" 20
  | .i53_of_int, [_] | .i53_of_nat, [_] => call "i53" 20
  | .n53_to_nat, [_] | .i53_to_int, [_] | .n53_to_i53, [_] => mk [.a 0 19] 19
  | .i53_to_n53, [_] => mk [.s "[", .a 0 1, .s ", 0].max"] 20
  | .n53_min, [_, _] | .i53_min, [_, _] => mk [.s "[", .a 0 1, .s ", ", .a 1 1, .s "].min"] 20
  | .n53_max, [_, _] | .i53_max, [_, _] => mk [.s "[", .a 0 1, .s ", ", .a 1 1, .s "].max"] 20
  | .i53_neg, [_] => mk [.s "-", .a 0 18] 17
  | .stack_new, [] => mk [.s (← rt (IR.Prim.name .stack_new))] 20
  | .stack_push, [_, _] => call (IR.Prim.name .stack_push) 20
  | .stack_top, [_] => call (IR.Prim.name .stack_top) 20
  | .stack_pop, [_] => call (IR.Prim.name .stack_pop) 20
  | .nat_max, [_, _] => mk [.s "[", .a 0 1, .s ", ", .a 1 1, .s "].max"] 19
  | .nat_min, [_, _] => mk [.s "[", .a 0 1, .s ", ", .a 1 1, .s "].min"] 19
  -- in-place updates of an array nothing else holds (Leanto/InPlace.lean)
  | .array_own, [xs] =>
    -- a literal (`#[a, b]`, `[]`) is a fresh array already (Leanto/Own.lean)
    let rec freshLit : IR.Expr → Bool
      | .prim .array_empty _ | .prim .list_nil [] => true
      | .prim .array_push [ys, _] | .prim .list_cons [_, ys] => freshLit ys
      | _ => false
    if freshLit xs then mk [.a 0 19] 19 else prop "dup"
  | .array_push_owned, [_, _] => call "push_owned"
  -- a string built in place (Leanto/InPlace.lean)
  | .array_freeze, [_] | .strbuf_str, [_] => pass 0
  -- a consuming entry point's arguments and result (Leanto/Own.lean,
  -- `hostConsume`): the development checks (`LEANTO_DEV=1`) in the runtime
  | .consume_arg, [_, .lit (.str w)] =>
    -- (`stepConsume: s` → `step_consume: s`, the method's Ruby name)
    let w := match w.splitOn ": " with
      | [f, p] => s!"{snake f}: {p}"
      | _ => w
    mk [.s s!"{← rt (IR.Prim.name .consume_arg)}(", .a 0 1, .s s!", {strLit w})"] 19
  | .consume_ret, _ => call (IR.Prim.name .consume_ret)
  | .strbuf_of, [_] => mk [.s "::String.new(", .a 0 1, .s ")"] 19
  | .strbuf_push, [_, _] | .strbuf_append, [_, _] => mk [.s "(", .a 0 13, .s " << ", .a 1 14, .s ")"] 20
  | op, _ => call op.name

-- Statements

/-- The tree of a block; `tail`: its value is the value of the enclosing method or
lambda, so a final `return e` is written `e`. -/
partial def bBlock (b : List Stmt) (tail : Bool := false) : PM (List RStmt) := do
  let n := b.length
  b.zipIdx.mapM fun (s, i) => bStmt s (tail && i + 1 == n)

partial def bStmt (s : Stmt) (tail : Bool) : PM RStmt := do
  match s with
  | .let_ n t e =>
    let v ← coerceTo t e
    addLocal n t
    return .local n (← idOf n) t false v
  -- a join point parameter: Ruby locals assigned in a branch stay visible after it
  | .declare n t => do addLocal n t; return .declare n t
  | .var_ n t e =>
    let v ← coerceTo t e
    addLocal n t
    return .local n (← idOf n) t true v
  | .assign ts => return .assign (← ts.mapM fun (n, e) => do pure (RAssign.mk n (← idOf n) (← bE e)))
  | .continue_ => return .continue_
  | .return_ e =>
    match (← get).ret with
    | some t => return .ret tail (← coerceTo t e)
    | none => return .ret tail (← bE e)
  | .unreachable_ => return .unreachable (← rt "unreachable")
  -- a block scope gives each iteration its own locals for the lambdas to capture
  | .loop b => return .loop (capturesLoopLocal b) (← bBlock b)
  | .if_ c t e => return .if_ (← bE c) (← bBlock t tail) (← bBlock e tail)
  | .match_ d t arms dflt => bMatch d t arms dflt tail

/-- The bindings of the fields of an arm that its body uses: `(id, sfx)`, written
`id = x<sfx>` (`h = x[0]`). -/
partial def bBinds (bs : List (String × String)) (body : List Stmt) (access : String → String)
    (fieldTy : String → Ty) : PM (List (String × String)) := do
  let counts := countBlock none {} body
  let mut out := []
  for (f, l) in bs do
    if counts.contains l then
      addLocal l (fieldTy f)
      out := out ++ [(← idOf l, access f)]
  return out

partial def bMatch (d : IR.Expr) (t : Ty) (arms : List Arm) (dflt : Option (List Stmt))
    (tail : Bool) : PM RStmt := do
  let sc ← bE d
  let dfltT ← match dflt with
    | some b => do pure (some (← bBlock b tail))
    | none => pure none
  let unreach ← rt "unreachable"
  -- the arms in the IR's order, each with the lines binding its fields
  let armsT (access : String → String → String) (fty : String → String → Ty) (pat : String → PM String) :
      PM (List RArm) := arms.mapM fun (.mk c bs b) => do
    let pre ← bBinds bs b (access c) (fty c)
    return RArm.mk c bs (← pat c) pre (← bBlock b tail)
  let twoWay (a b sfx : String) (access : String → String → String) (fty : String → String → Ty) : PM RStmt := do
    return .match_ sc t (← armsT access fty (fun _ => pure "")) dfltT (.twoWay a b sfx unreach)
  match t with
  | .list et =>
    twoWay "nil" "cons" ".nil?" (fun _ f => if f == "head" then ".head" else ".tail")
      (fun _ f => if f == "head" then et else .list et)
  | .option et =>
    twoWay "none" "some" s!".equal?({← rtConst "NONE"})" (fun _ _ => ".value") (fun _ _ => et)
  | .except e a =>
    twoWay "ok" "error" s!".is_a?({← rtConst "Ok"})" (fun c _ => if c == "ok" then ".value" else ".error")
      (fun c _ => if c == "ok" then a else e)
  | .named n _ =>
    let decl := (← read).types[n]?
    let isEnum := match decl with | some (.enum ..) => true | _ => false
    let ctorFields (c : String) : List Field := match decl with
      | some (.union _ _ cs) => (cs.find? (·.name == c)).map (·.fields) |>.getD []
      | _ => []
    if arms.isEmpty then
      return .match_ sc t [] dfltT (.dfltOnly unreach)
    let tyRef ← typeRef n
    let pat (c : String) : PM String := pure (if isEnum then ":" ++ localId c else s!"{tyRef}::{ctorConst c}")
    let fty (c f : String) : Ty := ((ctorFields c).find? (·.name == f)).map (·.ty) |>.getD .unit
    -- no Lean value gets to the `else`; a host value of another kind does
    return .match_ sc t (← armsT (fun _ f => s!".{member f}") fty pat) dfltT
      (.caseWhen (← rt "bad_ctor") (strLit n.toString))
  | _ =>
    discard <| refuse s!"a match on a value of type {repr t}"
    return .unreachable unreach
end

/-! ## The boundary with host code

Inside generated code a `List` is a chain of `Rt::Cons` cells ending in nil and an
`Option` is `Rt::NONE` or `Rt::Some.new(v)` (runtime.rb, `Cons`): the Core IR's values.
Host code keeps the forms it always had: arrays, nil-or-value (boxed in `Some` where
the value can be nil). An exported function converts its arguments in and its result out
(`convE`). A structure or union whose fields hold such values (`convTypes`) has a twin
class in its module's `LeanImpl`, which generated code builds and matches, so that the
host class keeps its RBS signature. -/

/-- `t` with type parameters replaced. -/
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

/-- Values of `t` have another form inside generated code than in host code: it holds a
list or an option, directly or in a field of a user type at its type arguments (`seen`:
the instances already being looked through, so a recursive type is looked at once). -/
partial def needsConvIn (types : Std.HashMap Name TypeDecl) (conv : Std.HashSet Name)
    (t : Ty) (seen : List Ty := []) : Bool :=
  let go (u : Ty) := needsConvIn types conv u seen
  match t with
  | .list _ | .option _ => true
  | .array t => go t
  | .except a b | .prod a b | .map a b | .tmap a b => go a || go b
  | .fn as r => as.any go || go r
  | .named n as =>
    conv.contains n || (!as.isEmpty && !seen.contains t &&
      match types[n]? with
      | some d =>
        let ps := match d with
          | .struct _ ps _ | .union _ ps _ => ps
          | .enum .. => []
        (Common.fieldTys d).any fun f => needsConvIn types conv (substTy (ps.zip as) f) (t :: seen)
      | none => false)
  | _ => false

/-- The user types a field of which holds a list or an option, directly or through
another such type: the least fixed point. -/
def convTypes (types : Std.HashMap Name TypeDecl) : Std.HashSet Name := Id.run do
  let mut s : Std.HashSet Name := {}
  for _ in [0:types.size + 1] do
    let s' := types.fold (init := s) fun acc n d =>
      if acc.contains n then acc else
      if (Common.fieldTys d).any (needsConvIn types acc ·) then acc.insert n else acc
    if s'.size == s.size then break
    s := s'
  return s

def needsConv (t : Ty) : PM Bool := do return needsConvIn (← read).types (← read).conv t


/-- The fields of a structure, or of each constructor of a union, at type arguments `args`. -/
def declFields (d : TypeDecl) (args : List Ty) : List (String × List Field) :=
  let inst (ps : List String) (fs : List Field) := fs.map fun f => { f with ty := substTy (ps.zip args) f.ty }
  match d with
  | .struct _ ps fs => [("", inst ps fs)]
  | .union _ ps cs => cs.map fun c => (c.name, inst ps c.fields)
  | .enum .. => []

mutual
/-- `v` (an expression) of type `t` converted to the form inside generated code (`toI`)
or to the host's: an expression. `d` numbers block parameters. -/
partial def convE (toI : Bool) (t : Ty) (v : String) (d : Nat := 0) : PM String := do
  if !(← needsConv t) then return v
  let x := s!"x{d}"
  let elem (a : Ty) : PM (Option String) := do
    if !(← needsConv a) then return none
    return some (← convE toI a x (d + 1))
  let blk (c : Option String) : String := match c with
    | some c => s!" \{ |{x}| {c} }"
    | none => ""
  let dir (i h : String) : String := if toI then i else h
  match t with
  | .list a => return s!"{← rt (dir "list_in" "list_out")}({v}){blk (← elem a)}"
  | .array a =>
    match toI, ← elem a with
    | true, some c => return s!"{v}.map \{ |{x}| {c} }"
    | true, none => return v
    | false, some c => return s!"{v}.map \{ |{x}| {c} }"
    | false, none => return v
  | .option a =>
    let f := if a.nullable then dir "boxed_in" "boxed_out" else dir "opt_in" "opt_out"
    return s!"{← rt f}({v}){blk (← elem a)}"
  | .prod a b =>
    return s!"({v}).then \{ |{x}| [{← convE toI a s!"{x}[0]" (d + 1)}, {← convE toI b s!"{x}[1]" (d + 1)}] }"
  | .except e a =>
    let ok ← rtConst "Ok"
    let err ← rtConst "Err"
    return s!"({v}).then \{ |{x}| {x}.is_a?({ok}) ? {ok}.new({← convE toI a s!"{x}.value" (d + 1)}) : {err}.new({← convE toI e s!"{x}.error" (d + 1)}) }"
  | .map k w =>
    return s!"{← rt "map_conv"}({v}) \{ |k{d}, {x}| [{← convE toI k s!"k{d}" (d + 1)}, {← convE toI w x (d + 1)}] }"
  | .tmap k w =>
    return s!"{← rt "tmap_conv"}({v}) \{ |k{d}, {x}| [{← convE toI k s!"k{d}" (d + 1)}, {← convE toI w x (d + 1)}] }"
  | .fn as r =>
    -- a function crossing the boundary: its arguments go the other way
    let ps := as.mapIdx fun i _ => s!"a{d}_{i}"
    let cargs ← (as.zip ps).mapM fun (a, p) => convE (!toI) a p (d + 1)
    let head := if ps.isEmpty then "->" else s!"->({", ".intercalate ps})"
    return s!"({v}).then \{ |f{d}| {head} \{ {← convE toI r s!"f{d}.({", ".intercalate cargs})" (d + 1)} } }"
  | .named _ _ => return s!"{← convHelper toI t}({v})"
  | _ => return v

/-- The helper converting a value of the user type `t` (written once per module and
type, in the module's `LeanImpl`): its full name. -/
partial def convHelper (toI : Bool) (t : Ty) : PM String := do
  let key := s!"{toI} {repr t}"
  let ctx ← read
  let home := s!"::{ctx.layout.moduleConst ctx.module}::{ctx.layout.impl ctx.module}"
  if let some (_, n, _) := (← get).helpers.find? (·.1 == key) then return s!"{home}.{n}"
  let name := s!"lean_to_{if toI then "i" else "h"}_{(← get).helpers.size + 1}"
  modify fun st => { st with helpers := st.helpers.push (key, name, "") }
  let .named n args := t | return s!"{home}.{name}"
  let some decl := ctx.types[n]? | return s!"{home}.{name}"
  -- (absolute: inside `LeanImpl` the bare name is the twin's)
  let host ← match ctx.symbols[n]? with
    | some s => do pure s!"{← symbolHome { s with inner := false }}::{s.ident}"
    | none => useSymbol n
  let twin ← typeRef n
  let (src, dst) := if toI then (host, twin) else (twin, host)
  let isTwin := ctx.conv.contains n
  -- the class built: the twin's `new`, or the host class's unchecked `lean_new` where it checks
  let newOf (ctor : String) : String :=
    if toI && isTwin then "new" else if ctx.guards.contains s!"{n}/{ctor}" then "lean_new" else "new"
  let build (cls ctor : String) (fs : List Field) : PM String := do
    if fs.isEmpty then return s!"{cls}.{newOf ctor}"
    let kws ← fs.mapM fun f => do return s!"{member f.name}: {← convE toI f.ty s!"v.{member f.name}" 1}"
    return s!"{cls}.{newOf ctor}({", ".intercalate kws})"
  let body ← match decl with
    | .struct .. =>
      let fs := ((declFields decl args).head?.map (·.2)).getD []
      pure s!"  {← build dst "" fs}\n"
    | .union .. =>
      let mut arms := ""
      for (c, fs) in declFields decl args do
        arms := arms ++ s!"  when {src}::{ctorConst c} then {← build s!"{dst}::{ctorConst c}" c fs}\n"
      pure s!"  case v\n{arms}  else {← rt "bad_ctor"}(v, {strLit n.toString})\n  end\n"
    | .enum .. => pure "  v\n"
  let def_ := s!"def {name}(v)\n" ++ (body.replace "\n  " "\n  ") ++ "end\n"
  modify fun st => { st with helpers := st.helpers.map fun h => if h.1 == key then (key, name, def_) else h }
  return s!"{home}.{name}"
end

/-! ## Values from host code

What generated code takes from host code is checked where it enters
(docs/guide.md, "Ruby: values the host makes"): the arguments of
`@[leanto]` functions, and the fields of the structures and union values
host code builds (`Item.new`, `Item[...]`, `item.with(...)`), when it
builds them. Generated code builds its own with `lean_new`/`lean_with`,
which do not check. So a value inside a structure was checked when that
structure was built, and a check of a structure or union is `is_a?`. -/

/-- Whether a value of type `t` from host code is checked at all (a type
parameter's, `Unit`'s are not). -/
partial def needsCheck (types : Std.HashMap Name TypeDecl) : Ty → Bool
  | .var _ | .unit | .index | .strBuf => false
  | .option t => needsCheck types t
  | .named n _ => types.contains n
  | _ => true

/-- Whether the check of `t` can return another object than it was given: a
string converted to UTF-8 (`str!`), or something holding one, or a host
function wrapped to check its result. -/
partial def mayConvert (types : Std.HashMap Name TypeDecl) : Ty → Bool
  | .string | .char => true
  | .list t | .array t | .option t => mayConvert types t
  | .except a b | .prod a b | .map a b => mayConvert types a || mayConvert types b
  | .tmap _ _ => true
  | .fn _ r => needsCheck types r
  | _ => false

/-- An expression that checks `v` (an expression without side effects), of
type `t` refined by `r`, and is its value (`Leanto::Rt` raises
`InvalidValueError` naming `lbl`, a Ruby string literal, or nothing for
`nil`); `none` if nothing is checked. `d` numbers block parameters. -/
partial def checkExpr (t : Ty) (r : Refine) (v : String) (lbl : Option String) (d : Nat := 0) :
    PM (Option String) := do
  let types := (← read).types
  let atArg := match lbl with | some a => s!", {a}" | none => ""
  let call (f : String) (extra : String := "") : PM (Option String) := do
    return some s!"{← rt f}({v}{extra}{atArg})"
  let x := s!"x{d}"
  -- the check of an element, in a block or a lambda: its path is added by
  -- the container's check
  let sub (t : Ty) (r : Refine) : PM (Option String) := checkExpr t r x none (d + 1)
  let lam (c : Option String) : String := match c with
    | some c => s!"->({x}) \{ {c} }"
    | none => "nil"
  let rs (n : Nat) : List Refine := r.argsOf n
  match t, r with
  | .nat, .fin n => call "fin!" s!", {n}"
  | .nat, _ => call "nat!"
  | .int, _ => call "int!"
  | .uint b, _ => call "uint!" s!", {b}"
  | .sint b, _ => call "sint!" s!", {b}"
  | .bounded false, _ => call "n53!"
  | .bounded true, _ => call "i53!"
  | .bool, _ => call "bool!"
  | .string, _ => call "str!"
  | .char, _ => call "char!"
  | .list t, _ | .array t, _ =>
    let (size, er) := match r with
      | .vector n e => (some n, e)
      | r => (none, (r.argsOf 1).headD .plain)
    let sizeArg := match size with | some n => s!", size: {n}" | none => ""
    -- the commonest elements, checked by Ruby's own loops (`Leanto::Rt.nats!`)
    let fast : Option String ← match size, er, t with
      | none, .plain, .nat => pure (some s!"{← rt "nats!"}({v}{atArg})")
      | none, .plain, .int => pure (some s!"{← rt "ints!"}({v}{atArg})")
      | none, .plain, .uint b => pure (some s!"{← rt "uints!"}({v}, {b}{atArg})")
      | none, .plain, .sint b => pure (some s!"{← rt "sints!"}({v}, {b}{atArg})")
      | none, .plain, .named n _ => match types[n]? with
        | some (.struct ..) | some (.union ..) => do
          let some sym := (← read).symbols[n]? | pure none
          pure (some s!"{← rt "list_of!"}({v}, {← symbolHome sym}::{sym.ident}, {strLit sym.ident}{atArg})")
        | _ => pure none
      | _, _, _ => pure none
    if let some f := fast then return some f
    match ← sub t er with
    | some c => return some s!"{← rt "list!"}({v}{atArg}{sizeArg}) \{ |{x}| {c} }"
    | none => return some s!"{← rt "list!"}({v}{atArg}{sizeArg})"
  | .option t, _ =>
    if t.nullable then
      match ← sub t ((rs 1).headD .plain) with
      | some c => return some s!"{← rt "some!"}({v}{atArg}) \{ |{x}| {c} }"
      | none => return some s!"{← rt "some!"}({v}{atArg})"
    -- `nil`, or a value checked as itself (at the same path)
    match ← checkExpr t ((rs 1).headD .plain) x lbl (d + 1) with
    | some c => return some s!"{← rt "opt!"}({v}) \{ |{x}| {c} }"
    | none => return none
  | .except e a, _ =>
    let ers := rs 2
    call "except!" s!", {lam (← sub a (ers.getD 1 .plain))}, {lam (← sub e (ers.getD 0 .plain))}"
  | .prod a b, _ =>
    let prs := rs 2
    call "pair!" s!", {lam (← sub a (prs.getD 0 .plain))}, {lam (← sub b (prs.getD 1 .plain))}"
  | .map k .unit, _ => call "map!" s!", {lam (← sub k ((rs 2).headD .plain))}, nil"
  | .map k w, _ =>
    let mrs := rs 2
    call "map!" s!", {lam (← sub k (mrs.getD 0 .plain))}, {lam (← sub w (mrs.getD 1 .plain))}"
  | .tmap _ _, _ => call "tree_map!" ""
  | .fn _ ret, _ =>
    match ← sub ret .plain with
    | some c => return some s!"{← rt "fn!"}({v}{atArg}) \{ |{x}| {c} }"
    | none => call "fn!"
  | .named n _, _ =>
    -- absolute: inside a union's module, a constructor class can have the
    -- name of the type a field refers to (`Response::Payment` and `Payment`)
    let some sym := (← read).symbols[n]? | return none
    let ref := s!"{← symbolHome sym}::{sym.ident}"
    match types[n]? with
    | some (.enum ..) => call "enum!" s!", {ref}, {strLit sym.ident}"
    | some _ => call "is!" s!", {ref}, {strLit sym.ident}"
    | none => return none
  | _, _ => return none

/-- Whether host code's values of a structure or constructor with fields
`fs` are checked when built (they get `lean_new`). -/
def guarded (types : Std.HashMap Name TypeDecl) (m : Module) (n : Name) (ctor : String)
    (fs : List Field) : Bool :=
  fs.any (fun f => needsCheck types f.ty || !f.refine.isPlain) ||
    m.invariants.any fun i => i.type == n && i.ctor == ctor

/-- What makes a `Data` class check the values host code builds (`guarded`):
`new`, `[]` and `with` check the fields (`lean_checked`), and `lean_new`
and `lean_with`, for generated code, do not. `cls` is the class's name in
messages (`Shape::Circle`). -/
def guardBody (n : Name) (ctor : String) (cls : String) (fs : List Field) (ind : Nat) : PM String := do
  let types := (← read).types
  let mut lines : Array String := #[]
  let mut fixes : Array (String × String) := #[]
  for f in fs do
    let m := member f.name
    let some c ← checkExpr f.ty f.refine (selfMember f.name) (some (strLit s!"{cls}.{m}")) | continue
    if mayConvert types f.ty then
      let l := s!"lean_{m}"
      lines := lines.push s!"{l} = {c}"
      fixes := fixes.push (m, l)
    else lines := lines.push c
  -- the invariants a decoder checks (proof fields, bounds between fields)
  for i in (← read).mod.invariants do
    if i.type != n || i.ctor != ctor then continue
    match i.check with
    | .ok (f, as) =>
      let args := ", ".intercalate (as.map selfMember)
      lines := lines.push s!"{← rt "bad_value"}(self, {strLit s!"a {cls} whose {i.field} holds ({i.prop})"}) unless {← fnRef f}{args})"
    | .error why =>
      lines := lines.push s!"{← rt "bad_value"}(self, {strLit s!"a {cls} built by Lean code: its {i.field} ({i.prop}) cannot be checked here ({why})"})"
  let result := if fixes.isEmpty then "self" else
    let same := " && ".intercalate (fixes.toList.map fun (m, l) => s!"{l}.equal?({if keywords.contains m then s!"self.{m}" else m})")
    let kw := ", ".intercalate (fixes.toList.map fun (m, l) => s!"{m}: {l}")
    s!"{same} ? self : lean_with({kw})"
  let p1 := padOf (ind + 1)
  let p2 := padOf (ind + 2)
  return s!"{p1}# values host code builds are checked; generated code builds with lean_new and lean_with\n" ++
    s!"{p1}{← rt "guard"}(self)\n\n" ++
    s!"{p1}private def lean_checked\n" ++ String.join (lines.toList.map (s!"{p2}" ++ · ++ "\n")) ++
    s!"{p2}{result}\n{p1}end\n"

/-! ## Declarations -/

def typeDecl (d : TypeDecl) (ind : Nat) : PM String := do
  let pad := padOf ind
  let name ← useSymbol d.name
  let dc := (← read).dataConst
  let types := (← read).types
  let m := (← read).mod
  let define (fs : List Field) : String :=
    if fs.isEmpty then s!"{dc}.define" else s!"{dc}.define({", ".intercalate (fs.map (":" ++ member ·.name))})"
  match d with
  | .struct n _ fs =>
    if !guarded types m n "" fs then return s!"{pad}{name} = {define fs}\n"
    return s!"{pad}{name} = {define fs} do\n{← guardBody n "" name fs ind}{pad}end\n"
  | .enum _ cs _ => return s!"{pad}{name} = %i[{" ".intercalate (cs.map localId)}].freeze\n"
  | .union n _ cs =>
    -- each constructor's class includes the type's module, so that
    -- `v.is_a?(Shape)` (and RBS's `Shape`) means any `Shape`
    let self := "::" ++ "::".intercalate ((← read).layout.consts (← read).module ++ [name])
    let lines ← cs.mapM fun c => do
      let cn := ctorConst c.name
      if !guarded types m n c.name c.fields then
        return s!"{pad}  {cn} = {define c.fields} \{ include {self} }\n"
      return s!"{pad}  {cn} = {define c.fields} do\n{pad}    include {self}\n\n{← guardBody n c.name s!"{name}::{cn}" c.fields (ind + 1)}{pad}  end\n"
    return s!"{pad}module {name}\n{String.join lines}{pad}end\n"

/-- The twin of a type whose values have another form inside generated code (`Ctx.conv`):
a plain `Data` class (or one per constructor), unchecked, in the module's `LeanImpl`. -/
def twinDecl (d : TypeDecl) (ind : Nat) : PM String := do
  let pad := padOf ind
  let some sym := (← read).symbols[d.name]? | return ""
  let dc := (← read).dataConst
  let define (fs : List Field) : String :=
    if fs.isEmpty then s!"{dc}.define" else s!"{dc}.define({", ".intercalate (fs.map (":" ++ member ·.name))})"
  match d with
  | .struct _ _ fs => return s!"{pad}{sym.ident} = {define fs}\n"
  | .union _ _ cs =>
    let lines := cs.map fun c => s!"{pad}  {ctorConst c.name} = {define c.fields}\n"
    return s!"{pad}module {sym.ident}\n{String.join lines}{pad}end\n"
  | .enum .. => return ""

/-- A function host code calls: `@[leanto]`, not `@[leanto private]` or
Lean `private`. -/
def isPublic (m : Module) (f : FnDecl) : Bool := f.exported && !m.isHidden f.name

/-- How each IR local of `f` is written (before `localId`): `FnDecl.uniqueLocals
localId`'s renaming (`N` and `n` are both `n` in Ruby). The tree keeps the IR's
names and writes these (`Ctx.ren`). -/
def localRen (f : FnDecl) : Std.HashMap String String :=
  let names := (IR.localsOfBlock (f.params.map (·.1)).toArray f.body).toList
  let m := IR.disambiguate localId names
  names.foldl (fun acc n => acc.insert n (m.getD n n)) {}

/-- A function: its body, printed at `ind` (in `LeanImpl` when `inner`), and
for a function host code calls (`isPublic`) its public method, which checks
the arguments (`needsCheck`; an unused one is not checked) and calls the
body. Generated code calls the body. -/
def fnDecl (f : FnDecl) (ind : Nat) (inner : Bool) : PM (String × Option String) := do
  let ren := localRen f
  withReader ({ · with inner, ren }) do
  let loose := looseLocals (← read).sigs f
  modify fun st => { st with locals := {}, loose, ret := some f.ret }
  let pad := padOf ind
  let name ← useSymbol f.name
  let used := countBlock none {} f.body
  let ps ← f.params.mapM fun (n, t) => do
    addLocal n t
    let id ← idOf n
    return if used.contains n then id else "_" ++ id
  let src := match f.source with
    | some l => s!" ({l.file}:{l.line})"
    | none => ""
  let sig := if ps.isEmpty then name else s!"{name}({", ".intercalate ps})"
  let head := s!"{pad}# Lean: `{f.name}`{src}\n{pad}def {sig}\n"
  -- the body as a tree (Leanto/Backend/RubyAst.lean), printed: the only path to its text
  let errs0 := (← get).errors.size
  let tree ← bBlock f.body true
  let errs := (← get).errors
  if errs.size > errs0 then
    let loc := match f.source with
      | some l => s!"{l.file}:{l.line}:{l.col}: "
      | none => ""
    let fresh := (errs.extract errs0 errs.size).map fun why => s!"{loc}error: Ruby: {f.name}: {why}"
    modify fun st => { st with errors := errs.extract 0 errs0 ++ fresh }
  modify fun st => { st with trees := st.trees.push ⟨f.name, f.params, f.ret, tree⟩ }
  -- a constant the host does not call: computed once, as Lean does, and
  -- shared, frozen (Leanto/Own.lean then never updates it in place)
  let atomic := match f.body with
    | [.return_ (.lit _)] | [.return_ (.var _)] | [.return_ (.prim _ [])] => true
    | _ => false
  if ps.isEmpty && !f.exported && !atomic then
    let base := ((name.splitOn ".").getLast!.replace "?" "_query").replace "!" "_bang"
    let memo := "@" ++ String.ofList (base.toList.filter fun c => c.isAlphanum || c == '_')
    let pad1 := padOf (ind + 1)
    let value := match tree with
      | [.ret _ e] => Ast.exprAt e (ind + 1) 1
      | b => s!"-> \{\n{Ast.blockText b (ind + 2)}{pad1}}.()"
    let frozen ← rt "frozen"
    return (head ++ s!"{pad1}{← rt "memo"}(self, :{memo}) \{ {frozen}({value}) }\n{pad}end\n", none)
  let decl := head ++ s!"{Ast.blockText tree (ind + 1)}{pad}end\n"
  -- every body is in `LeanImpl` (`generate`); a function host code calls
  -- also gets a public method there, which checks the arguments first
  let m := (← read).mod
  if !inner || !isPublic m f then return (decl, none)
  -- the public method: arguments from host code checked (numbers of the
  -- parameter's kind, strings in UTF-8, lists element by element, …)
  let some sym := (← read).symbols[f.name]? | return (decl, none)
  let home ← symbolHome sym
  let pub := padOf (ind - 1)
  let pub1 := padOf ind
  let types := (← read).types
  let mut checks := ""
  for ((_, t), p) in f.params.zip ps do
    if p.startsWith "_" then continue
    if let some c ← withReader ({ · with inner := false }) (checkExpr t .plain p (some (strLit p))) then
      checks := checks ++ (if mayConvert types t then s!"{pub1}{p} = {c}\n" else s!"{pub1}{c}\n")
  -- the arguments in the form generated code has, and the result in the host's
  -- ("The boundary with host code")
  let args ← (f.params.zip ps).mapM fun ((_, t), p) => do
    if p.startsWith "_" then return p
    convE true t p
  let call := s!"{home}.{sym.ident}({", ".intercalate args})"
  let call ← convE false f.ret call
  let (lean, more) := (Common.consumeDoc? f).getD (f.name.toString, "")
  let contract := String.join ((Common.docLines f).map fun l => s!"{pub}# {l}\n")
  -- the host's `SystemStackError` becomes a leanto error that names the
  -- entry point (`Rt.too_deep`; docs/limitations.md, "Recursion depth")
  let rescue := s!"{pub}rescue SystemStackError => e\n{pub1}raise {← rt "too_deep"}(e, {strLit sym.ident})\n"
  let wrapper := s!"{pub}# Lean: `{lean}`{src}{more}\n{contract}{pub}def {sig}\n{checks}{pub1}{call}\n{rescue}{pub}end\n"
  return (decl, some wrapper)

/-! ## JSON codecs (docs/design.md §3.5)

For a codable type `T`, a module function `t_codec` returning a
`Leanto::Rt::Codec` (memoized; `t_codec(c_a, …)` from the codecs of the
parameters for a generic type), after the module's functions. Messages name
a type by its TS name, so that errors are the TypeScript decoders', word for
word. -/

/-- The symbol of the codec of type `n`. -/
def codecSym (n : Name) : Name := .str n "«leanto codec»"

/-- The symbol of the API JSON codec of type `n` (`--json api`). -/
def apiCodecSym (n : Name) : Name := .str n "«leanto api codec»"

/-- The codec symbol of `n` in the current mode. -/
def codecSymOf (n : Name) : PM Name := return if (← read).api then apiCodecSym n else codecSym n

/-- The symbol of the trace recorder of workflow `n` (`workflow_recorder`). -/
def recorderSym (n : Name) : Name := .str n "«leanto recorder»"

def codecVar (p : String) : String := "c_" ++ snake (Common.typeVar p)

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
  | .var v => return ((← read).codecVars.lookup v).getD "nil"
  | .fn .. | .index | .strBuf => return "nil"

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

/-- The codec of a field: a compound one (`list_codec(item_codec)`) is built
on first use and kept in a local of the codec's method (`(fc1 ||= …)`), not
built again for every value. Lazily, since a recursive type's field codec
needs the type's own. -/
def fieldCodec (t : Ty) : PM String := do
  let c ← codecOf t
  if !c.contains '(' then return c
  let known := (← get).fieldCodecs
  let v ← match known.lookup c with
    | some v => pure v
    | none =>
      let v := s!"fc{known.length + 1}"
      modify fun st => { st with fieldCodecs := known ++ [(c, v)] }
      pure v
  return s!"({v} ||= {c})"

/-- `"key" => <v.field, encoded>` -/
def encField (f : Field) : PM String := do
  let v := s!"v.{member f.name}"
  let e ← match f.ty with
    | .string | .bool | .char => pure v
    | t => pure s!"{← fieldCodec t}.encode_value({v})"
  return s!"{strLit f.jsonKey} => {e}"

def decField (f : Field) : PM String := do
  -- a missing field of a nullable type is null in the API encoding (`api_decode_field`)
  let fn := if (← read).api then "api_decode_field" else "decode_field"
  return s!"{member f.name}: {← rt fn}(o, path, {strLit f.jsonKey}, {← if f.refine.isPlain then fieldCodec f.ty else codecOfR f.refine f.ty})"

/-- For each invariant of constructor `ctor` of type `n`, a line at `pad`
that raises unless its check holds of the decoded value `v`. -/
def checkLines (n : Name) (ctor : String) (pad : String) : PM (List String) := do
  ((← read).mod.checksOf n ctor).mapM fun (i, f, as) => do
    let args := ", ".intercalate (as.map fun a => s!"v.{member a}")
    return s!"{pad}raise {← rtConst "DecodeError"}.new(path, {strLit i.message}) unless {← useSymbol f}({args})\n"

/-- `opn items cls` on one line when it fits in 100 columns (after `col`
columns), else one item per line at indentation `ind + 1`. -/
def wrapped (opn cls : String) (items : List String) (ind col : Nat) : String :=
  let one := opn ++ ", ".intercalate items ++ cls
  if (padOf ind).length + col + one.length ≤ 100 then one
  else opn.trimAsciiEnd.toString ++ "\n" ++ String.join (items.map (padOf (ind + 1) ++ · ++ ",\n")) ++
    padOf ind ++ cls.trimAsciiStart.toString

def hashLit (items : List String) (ind col : Nat) : String :=
  if items.isEmpty then "{}" else wrapped "{ " " }" items ind col

/-- `cls` is `C.new` or `C.lean_new`. -/
def newCall (cls : String) (args : List String) (ind col : Nat) : String :=
  if args.isEmpty then cls else wrapped s!"{cls}(" ")" args ind col

/-- `Leanto::Rt::Codec.new(<encode>, <decode>)` at indentation `ind`. -/
def codecNew (d : TypeDecl) (tsName : String) (ind : Nat) : PM String := do
  let pad := padOf ind
  let codec ← rtConst (if (← read).api then "ApiCodec" else "Codec")
  let obj ← rt "decode_object"
  let (enc, dec) ← match d with
    | .struct _ _ fs =>
      let cls ← useSymbol d.name
      -- decoded values are checked by the decoder: built unchecked
      let cls := if (← read).guards.contains s!"{d.name}/" then cls ++ ".lean_new" else cls ++ ".new"
      let what := strLit s!"{Leanto.withArticle tsName} (an object)"
      let decs ← fs.mapM decField
      let chk ← checkLines d.name "" s!"{pad}    "
      let dec := if fs.isEmpty then
          if chk.isEmpty then s!"{pad}    {obj}(j, path, {what})\n{pad}    {cls}\n"
          else s!"{pad}    {obj}(j, path, {what})\n{pad}    v = {cls}\n" ++ String.join chk ++ s!"{pad}    v\n"
        else if chk.isEmpty then s!"{pad}    o = {obj}(j, path, {what})\n{pad}    {newCall cls decs (ind + 2) 0}\n"
        else s!"{pad}    o = {obj}(j, path, {what})\n{pad}    v = {newCall cls decs (ind + 2) 4}\n" ++
          String.join chk ++ s!"{pad}    v\n"
      pure (s!"{pad}    {hashLit (← fs.mapM encField) (ind + 2) 0}\n", dec)
    | .union n _ cs =>
      let tyRef ← useSymbol n
      let tags := s!"[{", ".intercalate (cs.map (strLit ·.jsonTag))}]"
      let what := strLit s!"{Leanto.withArticle tsName} (an object with a \"tag\")"
      let decTag := s!"{← rt "decode_tag"}(o, path, {strLit tsName}, {tags})"
      let encArm (c : Ctor) (ind col : Nat) : PM String := do
        return hashLit (s!"\"tag\" => {strLit c.jsonTag}" :: (← c.fields.mapM encField)) ind col
      let decArm (c : Ctor) (ind col : Nat) : PM String := do
        let new := if (← read).guards.contains s!"{n}/{c.name}" then "lean_new" else "new"
        return newCall s!"{tyRef}::{ctorConst c.name}.{new}" (← c.fields.mapM decField) ind col
      let dec0 := s!"{pad}    o = {obj}(j, path, {what})\n"
      match cs with
      | [c] =>
        let chk ← checkLines n c.name s!"{pad}    "
        let a0 ← decArm c (ind + 2) 0
        let a4 ← decArm c (ind + 2) 4
        let body := if chk.isEmpty then s!"{pad}    {a0}\n"
          else s!"{pad}    v = {a4}\n" ++ String.join chk ++ s!"{pad}    v\n"
        pure (s!"{pad}    {← encArm c (ind + 2) 0}\n", dec0 ++ s!"{pad}    {decTag}\n" ++ body)
      | _ =>
        let mut enc := s!"{pad}    case v\n"
        let mut dec := dec0 ++ s!"{pad}    case {decTag}\n"
        for c in cs do
          let isLast := c.name == (cs.getLast?.map (·.name)).getD ""
          let encW := s!"when {tyRef}::{ctorConst c.name} then "
          let decW := if isLast then "else " else s!"when {strLit c.jsonTag} then "
          enc := enc ++ s!"{pad}    {encW}{← encArm c (ind + 2) encW.length}\n"
          let chk ← checkLines n c.name s!"{pad}      "
          if chk.isEmpty then
            dec := dec ++ s!"{pad}    {decW}{← decArm c (ind + 2) decW.length}\n"
          else
            let decW := if isLast then "else" else s!"when {strLit c.jsonTag}"
            dec := dec ++ s!"{pad}    {decW}\n{pad}      v = {← decArm c (ind + 3) 4}\n" ++ String.join chk ++ s!"{pad}      v\n"
        enc := enc ++ s!"{pad}    else {← rt "bad_ctor"}(v, {strLit n.toString})\n"
        pure (enc ++ s!"{pad}    end\n", dec ++ s!"{pad}    end\n")
    | .enum .. => pure ("", "")
  return s!"{codec}.new(\n{pad}  lambda do |v|\n{enc}{pad}  end,\n{pad}  lambda do |j, path|\n{dec}{pad}  end\n{pad})"

def codecDecl (d : TypeDecl) (ind : Nat) : PM String := do
  let pad := padOf ind
  let tsName := Common.declIdent (← read).module d.name
  let name ← useSymbol (← codecSymOf d.name)
  let api := (← read).api
  let doc := if api then s!"{pad}# API JSON codec of `{tsName}` (Lean `{d.name}`, docs/proposals/api-json.md).\n"
    else s!"{pad}# JSON codec of `{tsName}` (Lean `{d.name}`, docs/design.md §3.5).\n"
  match d, Common.params d with
  | .enum _ cs ts, _ =>
    let table := ", ".intercalate (cs.map fun c => s!"{strLit (enumTag cs ts c)} => :{localId c}")
    -- the API codec of an enum is the canonical one as an `ApiCodec` (its top-level decode reads the API text)
    let enc := s!"{← rt "enum_codec"}({strLit tsName}, \{ {table} }.freeze)"
    let wrap ← rt "api_codec_of"
    let body := if api then s!"{wrap}({enc})" else enc
    return doc ++ s!"{pad}def {name}\n{pad}  {← rt "memo"}(self, :@{name}) \{ {body} }\n{pad}end\n"
  | _, [] =>
    modify fun st => { st with fieldCodecs := [] }
    let body ← codecNew d tsName (ind + 1)
    let locals := String.join ((← get).fieldCodecs.map fun (_, v) => s!"{pad}  {v} = nil\n")
    return doc ++ s!"{pad}def {name}\n{locals}{pad}  {← rt "memo"}(self, :@{name}) \{ {body} }\n{pad}end\n"
  | _, ps =>
    let vars := ps.map fun p => (p, codecVar p)
    modify fun st => { st with fieldCodecs := [] }
    let body ← withReader ({ · with codecVars := vars }) (codecNew d tsName (ind + 1))
    let locals := String.join ((← get).fieldCodecs.map fun (_, v) => s!"{pad}  {v} = nil\n")
    return doc ++ s!"{pad}def {name}({", ".intercalate (vars.map (·.2))})\n{locals}{pad}  {body}\n{pad}end\n"

/-! ## Workflow trace recorders (docs/workflows.md, proposals/recorders.md) -/

/-- The trace recorder of workflow `f` (`Common.workflows`' types `args`), a
module function at indentation `ind`: `workflow_recorder`, a
`Leanto::Rt::WorkflowRecorder` over the workflow's `start` and `resume` and
the codecs of its input, step and response. -/
def recorderDecl (f : FnDecl) (args : List Ty) (ind : Nat) : PM String := do
  let [i, s, r, p, a] := args | return ""
  let pad := padOf ind
  let name ← useSymbol (recorderSym f.name)
  -- (its `start` and `resume` taking and giving host values: "The boundary with host code")
  let wf ← convE false f.ret (← useSymbol f.name)
  let cls ← rtConst "WorkflowRecorder"
  let step ← codecOf (.named `Leanto.Step [s, r, a])
  let input ← codecOf i
  let response ← codecOf p
  return s!"{pad}# A recorder of the workflow `{f.name}` (docs/workflows.md): its `start` and\n" ++
    s!"{pad}# `resume`, recording the trace `leanto replay` reads.\n" ++
    s!"{pad}def {name}\n{pad}  w = {wf}\n" ++
    s!"{pad}  {cls}.new({strLit f.name.toString}, w.start, w.resume, input: {input}, step: {step}, response: {response})\n" ++
    s!"{pad}end\n"

def printModule (m : Module) (symbols : Std.HashMap Name Symbol) (types : Std.HashMap Name TypeDecl)
    (codable : Std.HashSet Name := {}) (layout : Layout := {}) (guards : Std.HashSet String := {})
    (api : Bool := false) (sigs : Std.HashMap Name (List Ty × Ty) := {}) : String × Array String × Array Ast.RFn :=
  let conv := convTypes types
  let comps := layout.consts m.name
  let depth := comps.length
  let body : PM String := do
    let ts ← m.types.mapM (typeDecl · depth)
    -- functions host code calls (`@[leanto]`) in the module, every other in
    -- its `LeanImpl`: the module's methods are its API
    let mut pub : List String := []
    let mut inn : List String := []
    for f in m.fns do
      let inner := (symbols[f.name]?.map (·.inner)).getD false
      let (decl, wrapper) ← fnDecl f (if inner then depth + 1 else depth) inner
      if inner then inn := inn ++ [decl] else pub := pub ++ [decl]
      if let some w := wrapper then pub := pub ++ [w]
    let cs ← (m.types.filter (codable.contains ·.name)).mapM (codecDecl · depth)
    -- the API JSON codecs (`--json api`), after the canonical ones
    let acs ← if api then
        withReader (fun c => { c with api := true }) ((m.types.filter (codable.contains ·.name)).mapM (codecDecl · depth))
      else pure []
    let rs ← (Common.workflows m codable.contains).mapM fun (f, args) => recorderDecl f args depth
    let fs := pub ++ cs ++ acs ++ rs
    let mf := if fs.isEmpty then [] else [s!"{padOf depth}module_function\n"]
    -- types host code does not see, used only in this module, are private:
    -- their constants can't be named from outside
    let sym (n : Name) := (symbols[n]?).map (":" ++ ·.ident)
    let privTypes := (m.types.filter (m.isLocal ·.name)).filterMap (sym ·.name)
    let privs := if privTypes.isEmpty then [] else [s!"{padOf depth}private_constant {", ".intercalate privTypes}\n"]
    -- of those, the ones used only in this module are private (not the
    -- invariant checks, which its classes and codecs call)
    let privFns := (m.fns.filter fun f => m.isLocal f.name && !m.checkFns.contains f.name &&
      (symbols[f.name]?.map (·.inner)).getD false).filterMap (sym ·.name)
    let privs1 := if privFns.isEmpty then "" else
      s!"\n{padOf (depth + 1)}private_class_method {", ".intercalate privFns}\n"
    -- the twins of the types whose values have another form inside generated code,
    -- and the helpers converting them at the boundary
    let twins ← (m.types.filter (conv.contains ·.name)).mapM (twinDecl · (depth + 1))
    let helpers := (← get).helpers.toList.map fun (_, _, d) =>
      String.join ((d.splitOn "\n").map fun l => if l.isEmpty then "" else padOf (depth + 1) ++ l ++ "\n")
    let impl := if inn.isEmpty && twins.isEmpty && helpers.isEmpty then [] else
      let p := padOf depth
      [s!"{p}# The bodies of the functions above and what they use, unchecked: generated code calls them, host code should not.\n{p}module {layout.impl m.name}\n" ++
        String.join (twins.map (· ++ "\n")) ++ s!"{padOf (depth + 1)}module_function\n\n" ++
        "\n".intercalate (inn ++ helpers) ++ privs1 ++ s!"{p}end\n"]
    return "\n".intercalate (ts ++ mf ++ fs ++ privs ++ impl)
  -- always `::Data`: inside `module Init`, a generated `Init::Data` module
  -- (from `Init.Data.*`, loaded first or not) would shadow the class
  let dataConst := "::Data"
  let ctx : Ctx := { module := m.name, layout, symbols, types, dataConst, mod := m, guards, conv, sigs }
  let (body, st) := (body.run ctx).run {}
  let here := layout.modulePath m.name
  let rtReq := if st.usesRt then [relRequire here "runtime.rb"] else []
  let reqs := st.requires.toArray.qsort (fun a b => a.lt b) |>.toList.map fun mod => relRequire here (layout.modulePath mod)
  let reqs := (rtReq ++ reqs).map fun r => s!"require_relative {strLit r}\n"
  let opens := String.join (comps.mapIdx fun i c => s!"{padOf i}module {c}\n")
  let closes := String.join ((List.range depth).reverse.map fun i => s!"{padOf i}end\n")
  let header := s!"# frozen_string_literal: true\n\n# @generated by leanto from `{m.name}`. Do not edit.\n"
  (header ++ (if reqs.isEmpty then "" else "\n" ++ String.join reqs) ++ "\n" ++ opens ++ body ++ closes,
    st.errors, st.trees)

/-! ## RBS signatures (`sig/`)

`sig/<module path>.rbs` for each module: its types (structures as `Data`
classes, an enum as a type alias of its symbols, a union as a module that
its constructors' classes include) and its public module functions and
codecs, with `sig/runtime.rbs` for the runtime's values (`Leanto::Rt::Ok`,
`PMap`, `Codec`, …). `rbs validate` checks them (bin/test). -/

def runtimeSig : String := include_str "../../runtime/rb/sig/leanto/runtime.rbs"

/-- An RBS type variable: `α` → `T3b1` (RBS's must be ASCII and capitalised). -/
def sigVar (v : String) : String :=
  match v.toList with
  | c :: rest => if c.isAlpha && rest.all (fun c => c.isAlphanum || c == '_') then v.capitalize
    else "T" ++ String.join (v.toList.map fun c => String.ofList (Nat.toDigits 16 c.toNat))
  | [] => "T"

/-- The RBS type alias of an enum (lowercase): `Level` → `level`. -/
def sigAlias (ident : String) : String := snake ident

/-- `t?`, parenthesised unless atomic. -/
def sigOpt (t : String) : String :=
  if t.startsWith "(" || !t.any (fun c => c == ' ' || c == '|' || c == '^') then t ++ "?" else s!"({t})?"

partial def sigTy (l : Layout) (symbols : Std.HashMap Name Symbol) (types : Std.HashMap Name TypeDecl) : Ty → String
  | .nat | .int | .uint _ | .sint _ | .bounded _ | .index => "::Integer"
  | .float => "::Float"
  | .string | .char | .strBuf => "::String"
  | .bool => "bool"
  | .unit => "nil"
  | .list t | .array t => s!"::Array[{sigTy l symbols types t}]"
  | .option t =>
    if t.nullable then s!"::Leanto::Rt::Some[{sigTy l symbols types t}]?" else sigOpt (sigTy l symbols types t)
  | .except e a => s!"(::Leanto::Rt::Ok[{sigTy l symbols types a}] | ::Leanto::Rt::Err[{sigTy l symbols types e}])"
  | .prod a b => s!"[{sigTy l symbols types a}, {sigTy l symbols types b}]"
  | .map k v => s!"::Leanto::Rt::map[{sigTy l symbols types k}, {sigTy l symbols types v}]"
  | .tmap k v => s!"::Leanto::Rt::TreeMap[{sigTy l symbols types k}, {sigTy l symbols types v}]"
  | .fn as r =>
    let r := sigTy l symbols types r
    s!"^({", ".intercalate (as.map (sigTy l symbols types))}) -> {r}"
  | .var v => sigVar v
  | .named n as =>
    match symbols[n]? with
    | none => "untyped"
    | some sym =>
      let path := "::" ++ l.moduleConst sym.module
      match types[n]? with
      | some (.enum ..) => s!"{path}::{sigAlias sym.ident}"
      | _ =>
        let args := if as.isEmpty then "" else s!"[{", ".intercalate (as.map (sigTy l symbols types))}]"
        s!"{path}::{sym.ident}{args}"

/-- Every type variable in `t`, in order. -/
partial def tyVars : Ty → List String
  | .list t | .array t | .option t => tyVars t
  | .except a b | .prod a b | .map a b | .tmap a b => tyVars a ++ tyVars b
  | .fn as r => as.flatMap tyVars ++ tyVars r
  | .named _ as => as.flatMap tyVars
  | .var v => [v]
  | _ => []

/-- `[A, B] ` for the variables, or nothing. -/
def sigQuant (vs : List String) : String :=
  let vs := vs.eraseDups
  if vs.isEmpty then "" else s!"[{", ".intercalate (vs.map sigVar)}] "

def sigModule (m : Module) (symbols : Std.HashMap Name Symbol) (types : Std.HashMap Name TypeDecl)
    (codable : Std.HashSet Name) (l : Layout) (api : Bool := false) : String := Id.run do
  let ty := sigTy l symbols types
  let comps := l.consts m.name
  let depth := comps.length
  let pad := padOf depth
  let ident (n : Name) : String := (symbols[n]?.map (·.ident)).getD "x"
  let dataClass (name : String) (ps : List String) (fs : List Field) (incl : Option String) (ind : Nat) : String :=
    let p := padOf ind
    let gen := if ps.isEmpty then "" else s!"[{", ".intercalate (ps.map sigVar)}]"
    let self := if ps.isEmpty then "instance" else s!"{name}{gen}"
    let q := sigQuant ps
    let pos := ", ".intercalate (fs.map fun f => ty f.ty)
    let kw := ", ".intercalate (fs.map fun f => s!"{member f.name}: {ty f.ty}")
    let incl := match incl with
      | some i => s!"{p}  include {i}{gen}\n"
      | none => ""
    let attrs := String.join (fs.map fun f => s!"{p}  attr_reader {member f.name}: {ty f.ty}\n")
    let news := if fs.isEmpty then s!"{p}  def self.new: {q}() -> {self}\n"
      else s!"{p}  def self.new: {q}({pos}) -> {self}\n{p}              | {q}({kw}) -> {self}\n"
    s!"{p}class {name}{gen} < ::Data\n{incl}{attrs}{news}{p}end\n"
  let mut items : List String := []
  for d in m.types do
    if m.isLocal d.name then continue
    let name := ident d.name
    match d with
    | .struct _ ps fs => items := items ++ [dataClass name ps fs none depth]
    | .enum _ cs _ =>
      items := items ++ [s!"{pad}{name}: ::Array[::Symbol]\n{pad}type {sigAlias name} = {" | ".intercalate (cs.map (":" ++ localId ·))}\n"]
    | .union _ ps cs =>
      let gen := if ps.isEmpty then "" else s!"[{", ".intercalate (ps.map sigVar)}]"
      let selfPath := "::" ++ "::".intercalate (comps ++ [name])
      let classes := cs.map fun c => dataClass (ctorConst c.name) ps c.fields (some selfPath) (depth + 1)
      items := items ++ [s!"{pad}module {name}{gen}\n{"\n".intercalate classes}{pad}end\n"]
  -- the module's methods: its `@[leanto]` functions (the others are in
  -- `LeanImpl`, generated code's own)
  for f in m.fns do
    if (m.name == `Lean && m.isLocal f.name) || (m.name != `Lean && !isPublic m f) then continue
    let q := sigQuant (f.params.flatMap (tyVars ·.2) ++ tyVars f.ret)
    let ps := ", ".intercalate (f.params.map (ty ·.2))
    items := items ++ [s!"{pad}def self.{ident f.name}: {q}({ps}) -> {ty f.ret}\n"]
  for d in m.types do
    if !codable.contains d.name then continue
    let ps := Common.params d
    let self := ty (.named d.name (ps.map .var))
    let args := ", ".intercalate (ps.map fun p => s!"::Leanto::Rt::Codec[{sigVar p}]")
    for s in (if api then [codecSym d.name, apiCodecSym d.name] else [codecSym d.name]) do
      let some sym := symbols[s]? | continue
      items := items ++ [s!"{pad}def self.{sym.ident}: {sigQuant ps}({args}) -> ::Leanto::Rt::Codec[{self}]\n"]
  for (f, args) in Common.workflows m codable.contains do
    let some sym := symbols[recorderSym f.name]? | continue
    let [i, s, r, p, a] := args | continue
    items := items ++ [s!"{pad}def self.{sym.ident}: () -> ::Leanto::Rt::WorkflowRecorder[{ty i}, {ty s}, {ty p}, {ty (.named `Leanto.Step [s, r, a])}]\n"]
  let opens := String.join (comps.mapIdx fun i c => s!"{padOf i}module {c}\n")
  let closes := String.join ((List.range depth).reverse.map fun i => s!"{padOf i}end\n")
  return s!"# @generated by leanto from `{m.name}`. Do not edit.\n\n{opens}{"\n".intercalate items}{closes}"

/-- `--rb-namespace A::B`: its modules, or an error. -/
def parseNamespace (s : String) : Except String (List String) := do
  let parts := s.splitOn "::"
  for p in parts do
    let ok := match p.toList with
      | c :: rest => c.isUpper && rest.all fun c => c.isAlphanum || c == '_'
      | [] => false
    unless ok do throw s!"error: --rb-namespace {s}: `{p}` is not a Ruby module name (a capital letter, then letters, digits or _)"
  if rubyCoreConsts.contains parts.head! then
    throw s!"error: --rb-namespace {s}: `{parts.head!}` is Ruby's own; choose a module of your library"
  return parts

/-- Generated top-level modules that would reopen one of Ruby's
(`rubyCoreConsts`), when there is no namespace: an error for each. -/
def rootClashes (mods : Array Module) (ns : List String) : List String :=
  if !ns.isEmpty then [] else
  let roots := (mods.toList.filter (·.name != `Lean)).map fun m => constName m.name.getRoot.toString
  roots.eraseDups.filterMap fun r =>
    if rubyCoreConsts.contains r then
      some s!"error: the Lean module `{r}` would be the Ruby module `{r}`, which is Ruby's own: generated code would reopen it. Pass --rb-namespace <Module> to nest the generated code in a module of yours, or rename the Lean module"
    else none

/-- The Ruby home of Lean's library helpers for `leanto gen <root>`:
`<root>::LeanLib`, numbered if the library has a module of that name. -/
def libModule (mods : Array Module) (root : Name) : Name := Id.run do
  let mut n : Name := .str root "LeanLib"
  let mut i := 2
  while mods.any (·.name == n) do
    n := .str root s!"LeanLib{i}"
    i := i + 1
  return n

/-! ## Tail recursion whose lambdas capture a parameter

`Lower` keeps such a function recursive (in Ruby, a lambda made in a loop
would see the loop's later values of the variable), so it used Ruby's stack:
SystemStackError at about 10,000 iterations (audit/rb #7). Here it becomes a
loop (`IR.tailLoop`) whose body starts by copying the captured parameters
into locals of its own (`i_ = i`), which the body reads: printed as `loop
do … end`, whose block gives each iteration fresh locals
(`capturesLoopLocal`), so each lambda keeps its iteration's value. -/

/-- `b` with the targets of its assignments (outside lambdas) renamed by `r`. -/
partial def renameAssigns (r : String → String) (b : List Stmt) : List Stmt := b.map fun
  | .assign ts => .assign (ts.map fun (n, e) => (r n, e))
  | .if_ c t e => .if_ c (renameAssigns r t) (renameAssigns r e)
  | .match_ x t arms d =>
    .match_ x t (arms.map fun | .mk c bs body => .mk c bs (renameAssigns r body)) (d.map (renameAssigns r))
  | .loop body => .loop (renameAssigns r body)
  | st => st

/-- `f` as a loop when its only self calls are tail calls, the parameters
its lambdas capture copied per iteration; `f` unchanged otherwise. -/
def tailLoopFresh (f : FnDecl) : FnDecl :=
  match tailLoop f with
  | some g@{ body := [.loop b], .. } =>
    let captured := lambdaRefsBlock false {} b
    let ps := g.params.filter (captured.contains ·.1)
    if ps.isEmpty then g else Id.run do
      let mut taken : Std.HashSet String := Std.HashSet.ofList (localsOfBlock (g.params.map (·.1)).toArray b).toList
      let mut fresh : List (String × String) := []
      for (p, _) in ps do
        let mut q := p ++ "_"
        while taken.contains q do q := q ++ "_"
        taken := taken.insert q
        fresh := fresh ++ [(p, q)]
      let to (n : String) : String := (fresh.lookup n).getD n
      let back (n : String) : String := ((fresh.find? (·.2 == n)).map (·.1)).getD n
      let copies := ps.map fun (p, t) => Stmt.let_ (to p) t (.var p)
      return { g with body := [.loop (copies ++ renameAssigns back (renameBlock to b))] }
  | some g => g
  | none => f

/-- All generated files: (root-relative path, contents), the located errors of the
bodies that could not be built as trees (`refuse`), and every function's tree.
`root` is the module generated (`leanto gen <root>`: Lean's library helpers go
under it), `ns` the modules of `--rb-namespace`. -/
def generateLog (mods : Array Module) (codecs := true) (root : Name := `Lean) (ns : List String := [])
    (api := false) : Array (String × String) × Array String × Array Ast.RFn := Id.run do
  let mods := mods.map fun m => { m with fns := m.fns.map tailLoopFresh }
  let layout : Layout := { lib := if root == `Lean then `Lean else libModule mods root, ns }
  -- types numbered where their identifiers collide (`P₁`, `P₂`: `P_`, `P_2`)
  let tids := Common.typeIdents mods
  let codable := if codecs then IR.codableTypes mods else {}
  let mut symbols : Std.HashMap Name Symbol := {}
  let mut types : Std.HashMap Name TypeDecl := {}
  for m in mods do
    for t in m.types do
      symbols := symbols.insert t.name { module := m.name, ident := constName (tids.getD t.name (Common.declIdent m.name t.name)), isType := true }
      types := types.insert t.name t
  -- the classes that check what host code builds (`guarded`)
  let mut guards : Std.HashSet String := {}
  for m in mods do
    for t in m.types do
      match t with
      | .struct n _ fs => if guarded types m n "" fs then guards := guards.insert s!"{n}/"
      | .union n _ cs =>
        for c in cs do
          if guarded types m n c.name c.fields then guards := guards.insert s!"{n}/{c.name}"
      | .enum .. => pure ()
  -- `LeanImpl`, numbered past a type or a module of that name
  let mut impls : Std.HashMap Name String := {}
  for m in mods do
    let mut k := 1
    let taken (c : String) : Bool := m.types.any (fun t => (symbols[t.name]?.map (·.ident)) == some c) ||
      mods.any (fun o => o.name == .str m.name c)
    while taken (if k == 1 then "LeanImpl" else s!"LeanImpl{k}") do k := k + 1
    if k > 1 then impls := impls.insert m.name s!"LeanImpl{k}"
  let layout := { layout with impls }
  for m in mods do
    -- `CountBelow` and `countBelow` are both `count_below`: number one of
    -- them (`fnOrder`)
    let (ids, _) := fnIdents m
    for f in m.fns do
      let id := ids.getD f.name (methodName (fnIdent m.name f.name))
      -- Lean's library helpers are all plumbing already (`LeanLib`)
      let inner := m.name != `Lean
      symbols := symbols.insert f.name { module := m.name, ident := id, isType := false, inner }
    -- codecs: `line_item_codec`, a `_` added while it names a function
    let mut taken : Std.HashSet String := Std.HashSet.ofList (m.fns.filterMap fun f => symbols[f.name]?.map (·.ident))
    for t in m.types do
      if codable.contains t.name then
        let mut id := snake (tids.getD t.name (Common.declIdent m.name t.name)) ++ "_codec"
        while taken.contains id do id := id ++ "_"
        taken := taken.insert id
        symbols := symbols.insert (codecSym t.name) { module := m.name, ident := id, isType := false }
        -- the API JSON codec: `line_item_api_codec` (docs/proposals/api-json.md)
        if api then
          let mut aid := snake (tids.getD t.name (Common.declIdent m.name t.name)) ++ "_api_codec"
          while taken.contains aid do aid := aid ++ "_"
          taken := taken.insert aid
          symbols := symbols.insert (apiCodecSym t.name) { module := m.name, ident := aid, isType := false }
    -- a trace recorder per workflow (Common.workflows): `workflow_recorder`
    for (f, _) in Common.workflows m codable.contains do
      let base := (symbols[f.name]?.map (·.ident)).getD (snake f.name.toString)
      let mut id := base ++ "_recorder"
      while taken.contains id do id := id ++ "_"
      taken := taken.insert id
      symbols := symbols.insert (recorderSym f.name) { module := m.name, ident := id, isType := false }
  let sigs : Std.HashMap Name (List Ty × Ty) := mods.foldl (init := {}) fun acc m =>
    m.fns.foldl (init := acc) fun acc f => acc.insert f.name (f.params.map (·.2), f.ret)
  let printed := mods.map fun m => (layout.modulePath m.name, printModule m symbols types codable layout guards api sigs)
  let files := printed.map fun (p, t, _) => (p, t)
  let errors := printed.foldl (fun acc (_, _, es, _) => acc ++ es) #[]
  let trees := printed.foldl (fun acc (_, _, _, ts) => acc ++ ts) #[]
  let sigs := mods.map fun m =>
    ("sig/" ++ String.ofList ((layout.modulePath m.name).toList.dropLast.dropLast.dropLast) ++ ".rbs", sigModule m symbols types codable layout api)
  -- one file that loads the whole library: `require_relative "gen/shelf"`
  -- for `leanto gen Shelf` (`shelf_all.rb` when a module is `shelf.rb`)
  let entry : Array (String × String) := if root == `Lean then #[] else
    let base := "/".intercalate (root.components.map (snake ∘ Common.sanitize ∘ (·.toString)))
    let path := if files.any (·.1 == base ++ ".rb") then base ++ "_all.rb" else base ++ ".rb"
    let reqs := (files.map (·.1)).qsort (· < ·) |>.toList.map fun f => s!"require_relative {strLit (relRequire path f)}\n"
    #[(path, s!"# frozen_string_literal: true\n\n# @generated by leanto: loads every module generated from `{root}`. Do not edit.\n\n{String.join reqs}")]
  let files := files ++ entry ++ sigs |>.push ("sig/runtime.rbs", runtimeSig)
  return (files.push ("runtime.rb", if api then runtimeSource else runtimeCanonical) |>.push (".rubocop.yml", rubocopConfig),
    errors, trees)

/-- All generated files: (root-relative path, contents) (`generateLog`). -/
def generate (mods : Array Module) (codecs := true) (root : Name := `Lean) (ns : List String := [])
    (api := false) : Array (String × String) :=
  (generateLog mods codecs root ns api).1

end Leanto.Backend.Ruby
