import Lean
import Leanto.Article
import Leanto.IR
import Leanto.Unrecurse
import Leanto.Backend.Common
import Leanto.Backend.RubyConsts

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
  /-- The function being printed and its depth parameter, when it calls
  itself inside a lambda (`selfInLambda`): its self calls count the depth
  and move to a fresh stack every `Leanto::Rt::STACK_LEVELS` levels. -/
  deep : Option (Name × String) := none
  /-- The structures and constructors (`"<type>/<ctor>"`, `""` for a
  structure) whose classes check what host code builds (`guarded`):
  generated code builds them with `lean_new`. -/
  guards : Std.HashSet String := {}
  /-- The API JSON encoding (docs/proposals/api-json.md): the codecs written
  here are the `<t>_api_codec`s, with the API leaves and containers. -/
  api : Bool := false

structure St where
  requires : Std.HashSet Name := {}
  usesRt : Bool := false
  /-- Types of the locals of the function being printed (for record updates). -/
  locals : Std.HashMap String Ty := {}
  /-- The compound field codecs of the codec being printed, each built once
  into a local (`fc1`), by expression. -/
  fieldCodecs : List (String × String) := []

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
  (.list_append, "+", 14, false), (.nat_shr, ">>", 13, true), (.nat_shl, "<<", 13, true)]

def paren (p : Nat) (min : Nat) (s : String) : String := if p < min then s!"({s})" else s

def padOf (ind : Nat) : String := String.join (List.replicate ind "  ")

/-- Does a variable bound in this loop body appear inside a lambda in it? -/
def capturesLoopLocal (b : List Stmt) : Bool :=
  let bound := boundIn b
  let refs := lambdaRefsBlock false {} b
  refs.toList.any bound.contains

/-- The elements of a chain of `list_cons`, and its tail unless it is `[]`. -/
def consChain : IR.Expr → List IR.Expr × Option IR.Expr
  | .prim .list_cons [h, t] => let (hs, r) := consChain t; (h :: hs, r)
  | .prim .list_nil [] => ([], none)
  | e => ([], some e)

/-- The base of a chain of `array_push` unless it is empty, and the elements
pushed, in order. -/
def pushChain : IR.Expr → Option IR.Expr × List IR.Expr
  | .prim .array_push [a, x] => let (b, xs) := pushChain a; (b, xs ++ [x])
  | .prim .array_empty _ | .prim .list_nil [] => (none, [])
  | e => (some e, [])

/-- `[a, b, c]`, broken into lines of about 100 columns when long (in a
statement at indentation `ind`). -/
def arrayLit (items : List String) (ind : Nat) : String := Id.run do
  let one := "[" ++ ", ".intercalate items ++ "]"
  if one.length ≤ 100 || items.length < 3 || items.any (·.contains '\n') then return one
  let mut lines : Array String := #[]
  let mut cur := ""
  for it in items do
    if cur.isEmpty then cur := it
    else if 2 * ind + cur.length + it.length + 4 > 100 then
      lines := lines.push (cur ++ ",")
      cur := it
    else cur := cur ++ ", " ++ it
  lines := lines.push cur
  let pad := String.join (List.replicate ind "  ")
  return "[\n" ++ "\n".intercalate (lines.toList.map (pad ++ "  " ++ ·)) ++ "\n" ++ pad ++ "]"

mutual
partial def expr (e : IR.Expr) (prec : Nat := 0) : PM String := do
  let (s, p) ← exprP e
  return paren p prec s

partial def args (as : List IR.Expr) : PM String := do
  return ", ".intercalate (← as.mapM (expr · 1))

partial def lambdaParams (ps : List (String × Ty)) (body : List Stmt) : PM (List String) := do
  let used := countBlock none {} body
  ps.mapM fun (n, t) => do
    addLocal n t
    return if used.contains n then localId n else "_" ++ localId n

/-- A lambda literal. -/
partial def lambda (ps : List (String × Ty)) (body : List Stmt) : PM String := do
  let ps ← lambdaParams ps body
  let head := if ps.isEmpty then "->" else s!"->({", ".intercalate ps})"
  match body with
  | [.return_ e] => return s!"{head} \{ {← expr e 0} }"
  | _ =>
    let ind := (← read).ind
    return s!"{head} \{\n{← block body (ind + 1) true}{padOf ind}}"

/-- `recv.meth(extra) { |ps| e }` for a single-expression lambda literal,
else `recv.meth(extra, &f)`. -/
partial def withFn (recv : String) (meth : String) (extra : List IR.Expr) (f : IR.Expr)
    (dot : String := ".") : PM (String × Nat) := do
  let extraS ← extra.mapM (expr · 1)
  match f with
  | .lambda ps _ [.return_ e] =>
    let ps ← lambdaParams ps [.return_ e]
    let bps := if ps.isEmpty then "" else s!"|{", ".intercalate ps}| "
    let call := if extraS.isEmpty then s!"{recv}{dot}{meth}" else s!"{recv}{dot}{meth}({", ".intercalate extraS})"
    return (s!"{call} \{ {bps}{← expr e 0} }", 19)
  | _ =>
    return (s!"{recv}.{meth}({", ".intercalate (extraS ++ ["&" ++ (← expr f 19)])})", 19)

partial def exprP : IR.Expr → PM (String × Nat)
  | .var n => return (localId n, 20)
  | .lit (.nat n) => return (toString n, 20)
  | .lit (.str s) => return (strLit s, 20)
  | .lit (.char c) => return (strLit (String.singleton c), 20)
  | .lit (.bool b) => return (toString b, 20)
  | .lit .unit => return ("nil", 20)
  | .lit (.float b) => return (s!"{← rt "f64_from_bits"}(0x{bitsHex b})", 20)
  | .lit (.sint _ n) => return (toString n, 20)
  | .call f as => do
    match (← read).deep with
    | some (g, d) =>
      if f == g then
        let name ← useSymbol f
        let a ← args as
        let withDepth := if as.isEmpty then s!"{d} + 1" else s!"{a}, {d} + 1"
        return (s!"{d} < {← rtConst "STACK_LEVELS"} ? {name}({withDepth}) : {← rt "on_fresh_stack"} \{ {name}({a}) }", 5)
      return (s!"{← useSymbol f}({← args as})", 19)
    | none => return (s!"{← useSymbol f}({← args as})", 19)
  | .apply f as => return (s!"{← expr f 19}.({← args as})", 19)
  | .field e f => return (s!"{← expr e 19}.{member f}", 19)
  | .construct t c fs => do
    match (← read).types[t]? with
    | some (.enum ..) => return (":" ++ localId c, 20)
    | some (.union ..) =>
      let cls := s!"{← useSymbol t}::{ctorConst c}"
      let new := if (← read).guards.contains s!"{t}/{c}" then "lean_new" else "new"
      if fs.isEmpty then return (s!"{cls}.{new}", 19)
      return (s!"{cls}.{new}({← kwargs fs})", 19)
    | _ =>
      let cls ← useSymbol t
      let g := (← read).guards.contains s!"{t}/"
      let new := if g then "lean_new" else "new"
      let withM := if g then "lean_with" else "with"
      -- `{ x with f := v }` copies most fields of `x`: print `x.with(f: v)`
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
        if k >= 2 && 2 * k >= fs.length then
          let rest := fs.filter fun (n, e) => !(match e with
            | .field (.var y) f => y == x && f == n | _ => false)
          if rest.isEmpty then return (localId x, 20)
          return (s!"{localId x}.{withM}({← kwargs rest})", 19)
        else return (s!"{cls}.{new}({← kwargs fs})", 19)
      | none =>
        if fs.isEmpty then return (s!"{cls}.{new}", 19)
        return (s!"{cls}.{new}({← kwargs fs})", 19)
  | .lambda ps _ body => return (← lambda ps body, 20)
  | .prim op as => prim op as

/-- Keyword arguments, shortened to `f:` when the value is the localId `f`. -/
partial def kwargs (fs : List (String × IR.Expr)) : PM String := do
  let fs ← fs.mapM fun (n, e) => do
    let v ← expr e 1
    let k := member n
    return if v == k then s!"{k}:" else s!"{k}: {v}"
  return ", ".intercalate fs

partial def bitOperand (e : IR.Expr) : PM String := expr e 16

/-- A shift amount modulo the width (folded for literals). -/
partial def shiftBy (b : IR.Expr) (bits : Nat) : PM String := do
  match b with
  | .lit (.nat k) => return toString (k % bits)
  | _ => return s!"({← expr b 16} % {bits})"

/-- `uint<bits>_<op>`: `Integer` arithmetic masked to the width. -/
partial def uintPrim (op : IR.Prim) (as : List IR.Expr) : PM (Option (String × Nat)) := do
  let rest := (op.name.drop 4).toString
  let some (bitsStr, name) := (match rest.splitOn "_" with
    | b :: n => some (b, "_".intercalate n)
    | _ => none) | return none
  let some bits := bitsStr.toNat? | return none
  let wrap (e : String) : String := s!"({e}) & {mask bits}"
  let bin (o : String) (p : Nat) : PM String := match as with
    | [a, b] => return s!"{← expr a p} {o} {← expr b (p + 1)}"
    | _ => return "?"
  let bit (o : String) : PM String := match as with
    | [a, b] => return s!"{← bitOperand a} {o} {← bitOperand b}"
    | _ => return "?"
  match name, as with
  | "add", _ => return some (wrap (← bin "+" 14), 12)
  | "sub", _ => return some (wrap (← bin "-" 14), 12)
  | "mul", _ => return some (wrap (← bin "*" 15), 12)
  | "div", [a, b] => return some (s!"{← rt (IR.Prim.name .nat_div)}({← args [a, b]})", 19)
  | "mod", [a, b] => return some (s!"{← rt (IR.Prim.name .nat_mod)}({← args [a, b]})", 19)
  | "and", _ => return some (← bit "&", 12)
  | "or", _ => return some (← bit "|", 11)
  | "xor", _ => return some (← bit "^", 11)
  -- Lean shifts by the amount modulo the width
  | "shl", [a, b] => return some (wrap s!"{← bitOperand a} << {← shiftBy b bits}", 12)
  | "shr", [a, b] => return some (s!"{← bitOperand a} >> {← shiftBy b bits}", 13)
  | "not", [a] => return some (s!"~{← expr a 17} & {mask bits}", 12)
  | "eq", _ => return some (← bin "==" 10, 9)
  | "lt", _ => return some (← bin "<" 11, 10)
  | "le", _ => return some (← bin "<=" 11, 10)
  | "to_nat", [a] => return some (← exprP a)
  | "of_nat", [a] => return some (s!"{← bitOperand a} & {mask bits}", 12)
  | _, _ => return none

/-- `sint<bits>_<op>` and the inter-width / uint-to-sint conversions: `Integer`
arithmetic wrapped to the width (Ruby huge integers are arbitrary precision,
so wraparound and the `min / -1` division overflow are explicit). Ruby `Integer#/`
floors, so `/` truncates toward zero through `rt.sint_div` (and `%` matches:
`rt.sint_mod` keeps the dividend's sign). Shifts move by the amount modulo
the width; `to_nat` clamps negatives to 0; `of_nat`/`of_int` take the value
modulo the width. `uint<bits>_to_sint<bits>` (`of_uint`) reinterprets. -/
partial def sintPrim (op : IR.Prim) (as : List IR.Expr) : PM (Option (String × Nat)) := do
  let some (bits, name) := Common.sintOpAny? op | return none
  let half := 2 ^ (bits - 1)
  let m := mask bits
  let wrap (e : String) : String := s!"((({e}) + {half}) & {m}) - {half}"
  let bin (o : String) (p : Nat) : PM String := match as with
    | [a, b] => return s!"{← expr a p} {o} {← expr b (p + 1)}"
    | _ => return "?"
  let shiftBy (b : IR.Expr) : PM String := match b with
    | .lit (.sint _ k) => return toString (k % (bits : Int))
    | _ => return s!"{← rt "sint_shift"}({← expr b 1}, {bits})"
  match name, as with
  | "add", _ => return some (wrap (← bin "+" 14), 12)
  | "sub", _ => return some (wrap (← bin "-" 14), 12)
  | "mul", _ => return some (wrap (← bin "*" 15), 12)
  | "div", [a, b] => return some (wrap s!"{← rt "sint_div"}({← args [a, b]})", 19)
  | "mod", [a, b] => return some (wrap s!"{← rt "sint_mod"}({← args [a, b]})", 19)
  | "and", _ => return some (wrap (← bin "&" 12), 8)
  | "or", _ => return some (wrap (← bin "|" 11), 7)
  | "xor", _ => return some (wrap (← bin "^" 11), 7)
  | "shl", [a, b] => return some (wrap s!"{← expr a 16} << {← shiftBy b}", 12)
  | "shr", [a, b] => return some (wrap s!"{← expr a 16} >> {← shiftBy b}", 13)
  | "not", [a] => return some (wrap s!"~{← expr a 17}", 12)
  | "neg", [a] => do
    let s ← expr a 16
    return some (wrap s!"-{if s.startsWith "-" then s!"({s})" else s}", 12)
  | "abs", [a] => return some (wrap s!"{← expr a 19}.abs", 12)
  | "pow", [a, b] => return some (wrap s!"{← rt "sint_pow"}({bits}, {← args [a, b]})", 19)
  | "eq", _ => return some (← bin "==" 10, 9)
  | "lt", _ => return some (← bin "<" 11, 10)
  | "le", _ => return some (← bin "<=" 11, 10)
  | "to_nat", [a] => return some (s!"[0, {← expr a 1}].max", 19)
  | "to_int", [a] => return some (← exprP a)
  | "to_uint", [a] => return some (s!"({← expr a 1}) & {m}", 12)
  | "of_nat", [a] | "of_uint", [a] => return some (wrap (← expr a 1), 12)
  | "of_int", [a] => return some (wrap (← expr a 1), 12)
  | "of_bool", [a] => return some (s!"{← expr a 1} ? 1 : 0", 3)
  | name', [a] =>
    if name'.startsWith "to_sint" then
      -- `sint<s>_to_sint<t>`: truncate to the target width `t` (in the name)
      let toBits := (name'.drop 7).toNat!
      let th2 := 2 ^ (toBits - 1)
      let tm := mask toBits
      return some (s!"(({← expr a 1} + {th2}) & {tm}) - {th2}", 12)
    else return none
  | _, _ => return none

partial def prim (op : IR.Prim) (as : List IR.Expr) : PM (String × Nat) := do
  if let some (_, o, p, nonAssoc) := binOps.find? (·.1 == op) then
    if let [a, b] := as then
      let p' := if o == ">>" || o == "<<" then 16 else p
      let lp := if nonAssoc then p' + 1 else p'
      return (s!"{← expr a (if o == ">>" || o == "<<" then 16 else lp)} {o} {← expr b (p' + 1)}", p)
  if op.name.startsWith "uint" then
    if let some r ← uintPrim op as then return r
  if let some r ← sintPrim op as then return r
  match op, as with
  | .bool_not, [.prim eq [a, b]] =>
    if eq == .nat_eq || eq == .string_eq || eq == .bool_eq || eq == .int_eq || eq == .char_eq
        || eq == .enum_eq then
      return (s!"{← expr a 10} != {← expr b 10}", 9)
    else return (s!"!{← expr (.prim eq [a, b]) 17}", 17)
  | .bool_not, [a] => return (s!"!{← expr a 17}", 17)
  | .int_neg, [a] =>
    -- `-(-a)`, not `--a`
    let s ← expr a 16
    return (s!"-{if s.startsWith "-" then s!"({s})" else s}", 16)
  | (IR.Prim.float .neg), [a] => return (s!"{← rt (IR.Prim.name (IR.Prim.float .neg))}({← expr a 1})", 19)
  | .int_of_nat, [a] => exprP a
  | .int_to_nat, [a] => return (s!"{← rt (IR.Prim.name .int_to_nat)}({← expr a 1})", 19)
  | .int_nat_abs, [a] => return (s!"{← expr a 19}.abs", 19)
  -- `**` binds tighter than unary minus; bitwise operands are parenthesised
  | .nat_pow, [a, b] => return (s!"{← expr a 19} ** {← expr b 18}", 18)
  | .nat_land, [a, b] => return (s!"{← bitOperand a} & {← bitOperand b}", 12)
  | .nat_lor, [a, b] => return (s!"{← bitOperand a} | {← bitOperand b}", 11)
  | .nat_xor, [a, b] => return (s!"{← bitOperand a} ^ {← bitOperand b}", 11)
  | .string_length, [s] => return (s!"{← expr s 19}.length", 19)
  | .char_to_nat, [c] | .char_val, [c] => return (s!"{← expr c 19}.ord", 19)
  | .string_to_list, [s] => return (s!"{← expr s 19}.chars", 19)
  | .string_to_utf8, [s] => return (s!"{← expr s 19}.bytes", 19)
  | .string_of_list, [cs] => return (s!"{← expr cs 19}.join", 19)
  | .string_singleton, [c] => exprP c
  | .list_foldl, [f, init, xs] => withFn (← expr xs 19) "reduce" [init] f
  | .list_map, [f, xs] => withFn (← expr xs 19) "map" [] f
  | .list_length, [xs] | .array_size, [xs] => return (s!"{← expr xs 19}.length", 19)
  | .list_reverse, [xs] => return (s!"{← expr xs 19}.reverse", 19)
  | .list_nil, [] => return ("[]", 20)
  -- a chain of `::` or `push` is one literal: `[a, b, *t]`, `[*a, x, y]`
  | .list_cons, [h, t] =>
    let (xs, rest) := consChain t
    let items ← (h :: xs).mapM (expr · 1)
    let items ← match rest with
      | some r => pure (items ++ ["*" ++ (← expr r 19)])
      | none => pure items
    return (arrayLit items (← read).ind, 20)
  | .array_push, [a, x] =>
    let (base, xs) := pushChain a
    let items ← (xs ++ [x]).mapM (expr · 1)
    let items ← match base with
      | some b => pure (("*" ++ (← expr b 19)) :: items)
      | none => pure items
    return (arrayLit items (← read).ind, 20)
  | .n53_add, [x, y] => return (s!"{← rt "add_n53"}({← expr x 1}, {← expr y 1})", 20)
  | .n53_sub, [x, y] => return (s!"{← rt "sub_n53"}({← expr x 1}, {← expr y 1})", 20)
  | .n53_mul, [x, y] => return (s!"{← rt "mul_n53"}({← expr x 1}, {← expr y 1})", 20)
  | .n53_div, [x, y] => return (s!"{← rt "div_n53"}({← expr x 1}, {← expr y 1})", 20)
  | .n53_mod, [x, y] => return (s!"{← rt "mod_n53"}({← expr x 1}, {← expr y 1})", 20)
  | .i53_add, [x, y] => return (s!"{← rt "add_i53"}({← expr x 1}, {← expr y 1})", 20)
  | .i53_sub, [x, y] => return (s!"{← rt "sub_i53"}({← expr x 1}, {← expr y 1})", 20)
  | .i53_mul, [x, y] => return (s!"{← rt "mul_i53"}({← expr x 1}, {← expr y 1})", 20)
  | .i53_div, [x, y] => return (s!"{← rt "div_i53"}({← expr x 1}, {← expr y 1})", 20)
  | .i53_mod, [x, y] => return (s!"{← rt "mod_i53"}({← expr x 1}, {← expr y 1})", 20)
  | .n53_lit, [.lit (.nat k)] | .i53_lit, [.lit (.nat k)] => return (toString k, 20)
  | .n53_of_nat, [x] => return (s!"{← rt "n53"}({← expr x 1})", 20)
  | .i53_of_int, [x] | .i53_of_nat, [x] => return (s!"{← rt "i53"}({← expr x 1})", 20)
  | .n53_to_nat, [x] | .i53_to_int, [x] | .n53_to_i53, [x] => return (← expr x 19, 19)
  | .i53_to_n53, [x] => return (s!"[{← expr x 1}, 0].max", 20)
  | .n53_min, [x, y] | .i53_min, [x, y] => return (s!"[{← expr x 1}, {← expr y 1}].min", 20)
  | .n53_max, [x, y] | .i53_max, [x, y] => return (s!"[{← expr x 1}, {← expr y 1}].max", 20)
  | .i53_neg, [x] => return (s!"-{← expr x 18}", 17)
  | .stack_new, [] => return (s!"{← rt (IR.Prim.name .stack_new)}", 20)
  | .stack_push, [st, x] => return (s!"{← rt (IR.Prim.name .stack_push)}({← expr st 1}, {← expr x 1})", 20)
  | .stack_top, [st] => return (s!"{← rt (IR.Prim.name .stack_top)}({← expr st 1})", 20)
  | .stack_pop, [st] => return (s!"{← rt (IR.Prim.name .stack_pop)}({← expr st 1})", 20)
  | .index_zero, [] => return ("0", 20)
  | .index_add, [i, k] => return (s!"{← expr i 14} + {← expr k 15}", 14)
  | .index_lt, [i, k] => return (s!"{← expr i 11} < {← expr k 11}", 10)
  | .list_done, [xs, i] => return (s!"{← expr i 11} >= {← expr xs 19}.length", 10)
  | .list_at, [xs, i] => return (s!"{← expr xs 19}[{← expr i 0}]", 19)
  | .list_drop, [xs, i] => return (s!"{← expr xs 19}.drop({← expr i 1})", 19)
  | .nat_max, [a, b] => return (s!"[{← args [a, b]}].max", 19)
  | .nat_min, [a, b] => return (s!"[{← args [a, b]}].min", 19)
  | .list_filter_map, [f, xs] => return (s!"{← rt "filter_map"}({← args [f, xs]})", 19)
  | .list_erase_idx, [xs, i] => return (s!"{← rt "erase_idx"}({← args [xs, i]})", 19)
  | .list_range, [n] => return (s!"(0...{← expr n 14}).to_a", 19)
  | .list_head_d, [xs, d] => return (s!"{← rt "head_d"}({← args [xs, d]})", 19)
  | .list_get_bang, [inst, xs, i] => return (s!"{← rt "get_bang"}({← args [inst, xs, i]})", 19)
  -- in-place updates of an array nothing else holds (Leanto/InPlace.lean)
  | .array_own, [xs] =>
    -- a literal (`#[a, b]`, `[]`) is a fresh array already (Leanto/Own.lean)
    let rec freshLit : IR.Expr → Bool
      | .prim .array_empty _ | .prim .list_nil [] => true
      | .prim .array_push [ys, _] | .prim .list_cons [_, ys] => freshLit ys
      | _ => false
    if freshLit xs then return (← expr xs 19, 19) else return (s!"{← expr xs 19}.dup", 19)
  | .array_push_owned, [a, x] => return (s!"{← rt "push_owned"}({← args [a, x]})", 19)
  | .list_append_owned, [a, b] => return (s!"{← rt "append_owned"}({← args [a, b]})", 19)
  -- a list built by `::` in reverse, a string built in place (Leanto/InPlace.lean)
  | .list_rev_own, [xs] | .list_unrev, [xs] => return (s!"{← expr xs 19}.reverse", 19)
  | .array_freeze, [xs] | .strbuf_str, [xs] => exprP xs
  -- a consuming entry point's arguments and result (Leanto/Own.lean,
  -- `hostConsume`): the development checks (`LEANTO_DEV=1`) in the runtime
  | .consume_arg, [v, .lit (.str w)] =>
    -- (`stepConsume: s` → `step_consume: s`, the method's Ruby name)
    let w := match w.splitOn ": " with
      | [f, p] => s!"{snake f}: {p}"
      | _ => w
    return (s!"{← rt (IR.Prim.name .consume_arg)}({← expr v 1}, {strLit w})", 19)
  | .consume_ret, es => return (s!"{← rt (IR.Prim.name .consume_ret)}({← args es})", 19)
  | .strbuf_of, [s] => return (s!"::String.new({← expr s 1})", 19)
  | .strbuf_push, [b, x] | .strbuf_append, [b, x] => return (s!"({← expr b 13} << {← expr x 14})", 20)
  | .list_sum, [xs] => return (s!"{← expr xs 19}.sum", 19)
  | .list_contains, [xs, x] => return (s!"{← expr xs 19}.include?({← expr x 1})", 19)
  | .list_elem, [x, xs] => return (s!"{← expr xs 19}.include?({← expr x 1})", 19)
  | .list_filter, [p, xs] => withFn (← expr xs 19) "select" [] p
  | .list_any, [xs, p] => withFn (← expr xs 19) "any?" [] p
  | .list_all, [xs, p] => withFn (← expr xs 19) "all?" [] p
  | .list_find, [p, xs] => withFn (← expr xs 19) "find" [] p
  | .list_is_empty, [xs] => return (s!"{← expr xs 19}.empty?", 19)
  | .list_head, [xs] => return (s!"{← expr xs 19}.first", 19)
  | .list_last, [xs] => return (s!"{← expr xs 19}.last", 19)
  | .list_zip_with, [f, xs, ys] => return (s!"{← rt "zip_with"}({← args [f, xs, ys]})", 19)
  | .list_partition, [p, xs] => withFn (← expr xs 19) "partition" [] p
  | .list_take, [n, xs] => return (s!"{← rt "take"}({← args [n, xs]})", 19)
  | .list_dropn, [n, xs] => return (s!"{← rt "drop"}({← args [n, xs]})", 19)
  | .list_zip, [xs, ys] => return (s!"{← rt "zip"}({← args [xs, ys]})", 19)
  | .list_replicate, [n, a] => return (s!"::Array.new({← args [n, a]})", 19)
  -- `o&.then { … }`: nil stays nil
  | .option_map, [f@(.lambda _ _ [.return_ _]), o] => withFn (← expr o 19) "then" [] f "&."
  | .option_get_d, [o@(.var _), d] => return (s!"{← expr o 19}.nil? ? {← expr d 6} : {← expr o 6}", 5)
  | .option_get_d, [o, d] => return (s!"{← rt "get_d"}({← args [o, d]})", 19)
  | .option_is_some, [o] => return (s!"!{← expr o 19}.nil?", 17)
  | .option_is_none, [o] => return (s!"{← expr o 19}.nil?", 19)
  | .array_empty, _ => return ("[]", 20)
  | .array_to_list, [xs] => exprP xs
  | .array_to_list_aux, [xs, acc] => return (s!"{← expr acc 14} + {← expr xs 15}", 14)
  | .array_get, [xs, i] => return (s!"{← expr xs 19}[{← expr i 0}]", 19)
  | .nat_repr, [n] | .int_repr, [n] => return (s!"{← expr n 19}.to_s", 19)
  | .string_intercalate, [sep, xs] => return (s!"{← expr xs 19}.join({← expr sep 1})", 19)
  | .option_none, [] => return ("nil", 20)
  | .option_some, [x] => exprP x
  -- an `Option` of a nullable type boxes its value (IR.lean, "Nested `Option`")
  | .option_some_boxed, [x] => return (s!"{← rtConst "Some"}.new({← expr x 1})", 19)
  | .prod_mk, [a, b] => return (s!"[{← args [a, b]}]", 20)
  | .prod_fst, [p] => return (s!"{← expr p 19}[0]", 19)
  | .prod_snd, [p] => return (s!"{← expr p 19}[1]", 19)
  | .except_ok, [x] => return (s!"{← rtConst "Ok"}.new({← expr x 1})", 19)
  | .except_error, [x] => return (s!"{← rtConst "Err"}.new({← expr x 1})", 19)
  | op, as => return (s!"{← rt op.name}({← args as})", 19)

-- Statements

/-- Print a block; `tail`: its value is the value of the enclosing method or
lambda, so a final `return e` prints as `e`. -/
partial def block (b : List Stmt) (ind : Nat) (tail : Bool := false) : PM String := do
  let mut out := ""
  let n := b.length
  for (s, i) in b.zipIdx do
    out := out ++ (← stmt s ind (tail && i + 1 == n))
  return out

partial def stmt (s : Stmt) (ind : Nat) (tail : Bool) : PM String := withReader ({ · with ind }) do
  let pad := padOf ind
  match s with
  | .let_ n t e =>
    let v ← expr e 1
    addLocal n t
    return s!"{pad}{localId n} = {v}\n"
  -- a join point parameter: Ruby locals assigned in a branch stay visible after it
  | .declare n t => do addLocal n t; return ""
  | .var_ n t e =>
    addLocal n t
    return s!"{pad}{localId n} = {← expr e 1}\n"
  | .assign [(n, e)] => return s!"{pad}{localId n} = {← expr e 1}\n"
  | .assign ts =>
    return s!"{pad}{", ".intercalate (ts.map (localId ·.1))} = {← args (ts.map (·.2))}\n"
  | .continue_ => return s!"{pad}next\n"
  | .return_ e =>
    if tail then return s!"{pad}{← expr e 0}\n"
    return s!"{pad}return {← expr e 0}\n"
  | .unreachable_ => return s!"{pad}{← rt "unreachable"}\n"
  | .loop b =>
    if capturesLoopLocal b then
      -- a block scope gives each iteration its own locals for the lambdas to capture
      return s!"{pad}loop do\n{← block b (ind + 1)}{pad}end\n"
    return s!"{pad}while true\n{← block b (ind + 1)}{pad}end\n"
  | .if_ c t e => ifStmt c t e ind tail
  | .match_ d t arms dflt => matchStmt d t arms dflt ind tail

partial def ifStmt (c : IR.Expr) (t e : List Stmt) (ind : Nat) (tail : Bool) : PM String := do
  let pad := padOf ind
  let cs ← expr c 0
  if t.isEmpty && e.isEmpty then return ""
  if t.isEmpty then
    return s!"{pad}unless {cs}\n{← block e (ind + 1) tail}{pad}end\n"
  let mut out := s!"{pad}if {cs}\n{← block t (ind + 1) tail}"
  let mut e := e
  repeat
    match e with
    | [.if_ c2 t2 e2] =>
      if t2.isEmpty then break
      out := out ++ s!"{pad}elsif {← expr c2 0}\n{← block t2 (ind + 1) tail}"
      e := e2
    | _ => break
  if !e.isEmpty then
    out := out ++ s!"{pad}else\n{← block e (ind + 1) tail}"
  return out ++ s!"{pad}end\n"

/-- Bindings of an arm's fields that its body uses. -/
partial def binds (bs : List (String × String)) (body : List Stmt) (access : String → PM String)
    (fieldTy : String → Ty) (ind : Nat) : PM String := do
  let pad := padOf ind
  let counts := countBlock none {} body
  let mut out := ""
  for (f, l) in bs do
    if counts.contains l then
      addLocal l (fieldTy f)
      out := out ++ s!"{pad}{localId l} = {← access f}\n"
  return out

partial def armOf (arms : List Arm) (dflt : Option (List Stmt)) (c : String) :
    List (String × String) × List Stmt :=
  match arms.find? (fun | .mk n _ _ => n == c) with
  | some (.mk _ bs b) => (bs, b)
  | none => ([], dflt.getD [.unreachable_])

partial def matchStmt (d : IR.Expr) (t : Ty) (arms : List Arm) (dflt : Option (List Stmt))
    (ind : Nat) (tail : Bool) : PM String := do
  let pad := padOf ind
  let x ← expr d 19
  let twoWay (cond : String) (a b : String) (accessA accessB : String → PM String)
      (tyA tyB : String → Ty) : PM String := do
    let (bsA, bodyA) := armOf arms dflt a
    let (bsB, bodyB) := armOf arms dflt b
    let partA := s!"{← binds bsA bodyA accessA tyA (ind + 1)}{← block bodyA (ind + 1) tail}"
    let partB := s!"{← binds bsB bodyB accessB tyB (ind + 1)}{← block bodyB (ind + 1) tail}"
    if partA.isEmpty then return s!"{pad}unless {cond}\n{partB}{pad}end\n"
    if partB.isEmpty then return s!"{pad}if {cond}\n{partA}{pad}end\n"
    return s!"{pad}if {cond}\n{partA}{pad}else\n{partB}{pad}end\n"
  let none' : String → Ty := fun _ => .unit
  match t with
  | .list et =>
    twoWay s!"{x}.empty?" "nil" "cons" (fun _ => pure "")
      (fun f => pure (if f == "head" then s!"{x}[0]" else s!"{x}.drop(1)")) none'
      (fun f => if f == "head" then et else .list et)
  | .option et =>
    twoWay s!"{x}.nil?" "none" "some" (fun _ => pure "")
      (fun _ => pure (if et.nullable then s!"{x}.value" else x)) none' (fun _ => et)
  | .except e a =>
    twoWay s!"{x}.is_a?({← rtConst "Ok"})" "ok" "error" (fun _ => pure s!"{x}.value")
      (fun _ => pure s!"{x}.error") (fun _ => a) (fun _ => e)
  | .named n _ =>
    let decl := (← read).types[n]?
    let isEnum := match decl with | some (.enum ..) => true | _ => false
    let ctorFields (c : String) : List Field := match decl with
      | some (.union _ _ cs) => (cs.find? (·.name == c)).map (·.fields) |>.getD []
      | _ => []
    if arms.isEmpty then
      return ← block (dflt.getD [.unreachable_]) ind tail
    let tyRef ← useSymbol n
    let mut out := s!"{pad}case {x}\n"
    for .mk c bs b in arms do
      let pat := if isEnum then ":" ++ localId c else s!"{tyRef}::{ctorConst c}"
      let fty (f : String) : Ty := ((ctorFields c).find? (·.name == f)).map (·.ty) |>.getD .unit
      out := out ++ s!"{pad}when {pat}\n{← binds bs b (fun f => pure s!"{x}.{member f}") fty (ind + 1)}{← block b (ind + 1) tail}"
    match dflt with
    | some b => out := out ++ s!"{pad}else\n{← block b (ind + 1) tail}"
    -- no Lean value gets here; a host value of another kind does
    | none => out := out ++ s!"{pad}else\n{padOf (ind + 1)}{← rt "bad_ctor"}({x}, {strLit n.toString})\n"
    return out ++ s!"{pad}end\n"
  | _ => return s!"{pad}{← rt "unreachable"} # unsupported match\n"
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

mutual
/-- Does `e` call `f` inside a lambda (`inLam`: `e` is in one)? -/
partial def callsInLambda (f : Name) (inLam : Bool) : IR.Expr → Bool
  | .call g as => (inLam && g == f) || as.any (callsInLambda f inLam)
  | .lambda _ _ b => callsInLambdaBlock f true b
  | .prim _ as => as.any (callsInLambda f inLam)
  | .apply g as => callsInLambda f inLam g || as.any (callsInLambda f inLam)
  | .field e _ => callsInLambda f inLam e
  | .construct _ _ fs => fs.any (callsInLambda f inLam ·.2)
  | _ => false

partial def callsInLambdaBlock (f : Name) (inLam : Bool) (b : List Stmt) : Bool := b.any fun
  | .let_ _ _ e | .var_ _ _ e | .return_ e => callsInLambda f inLam e
  | .assign ts => ts.any (callsInLambda f inLam ·.2)
  | .if_ c t e => callsInLambda f inLam c || callsInLambdaBlock f inLam t || callsInLambdaBlock f inLam e
  | .match_ x _ arms d => callsInLambda f inLam x || arms.any (fun (.mk _ _ b) => callsInLambdaBlock f inLam b) ||
      (d.map (callsInLambdaBlock f inLam)).getD false
  | .loop b => callsInLambdaBlock f inLam b
  | _ => false
end

/-- Does `f` call itself inside a lambda (`xs.map fun x => f x`)? Such a
recursion stays on the host's stack (Leanto/Machine.lean leaves it). -/
def selfInLambda (f : FnDecl) : Bool := callsInLambdaBlock f.name false f.body

/-- A function host code calls: `@[leanto]`, not `@[leanto private]` or
Lean `private`. -/
def isPublic (m : Module) (f : FnDecl) : Bool := f.exported && !m.isHidden f.name

/-- A function: its body, printed at `ind` (in `LeanImpl` when `inner`), and
for a function host code calls (`isPublic`) its public method, which checks
the arguments (`needsCheck`; an unused one is not checked) and calls the
body. Generated code calls the body. -/
def fnDecl (f : FnDecl) (ind : Nat) (inner : Bool) : PM (String × Option String) := do
  -- `N` and `n` are both `n` in Ruby
  let f := f.uniqueLocals localId
  -- recursion through a lambda stays on Ruby's stack: count its depth
  let deep := if selfInLambda f then
      let names := localsOfBlock (f.params.map (·.1)).toArray f.body
      let taken (d : String) : Bool := names.any (localId · == d)
      some (f.name, Id.run do
        let mut d := "depth"
        while taken d do d := d ++ "_"
        return d)
    else none
  withReader ({ · with inner, deep }) do
  modify fun st => { st with locals := {} }
  let pad := padOf ind
  let name ← useSymbol f.name
  let used := countBlock none {} f.body
  let ps ← f.params.mapM fun (n, t) => do
    addLocal n t
    return if used.contains n then localId n else "_" ++ localId n
  -- the body's own parameter (`depth = 0`), not the public method's
  let psBody := match deep with
    | some (_, d) => ps ++ [s!"{d} = 0"]
    | none => ps
  let src := match f.source with
    | some l => s!" ({l.file}:{l.line})"
    | none => ""
  let sig := if ps.isEmpty then name else s!"{name}({", ".intercalate ps})"
  let sigBody := if psBody.isEmpty then name else s!"{name}({", ".intercalate psBody})"
  let head := s!"{pad}# Lean: `{f.name}`{src}\n{pad}def {sigBody}\n"
  -- a constant the host does not call: computed once, as Lean does, and
  -- shared, frozen (Leanto/Own.lean then never updates it in place)
  let atomic := match f.body with
    | [.return_ (.lit _)] | [.return_ (.var _)] | [.return_ (.prim _ [])] => true
    | _ => false
  if ps.isEmpty && !f.exported && !atomic then
    let base := ((name.splitOn ".").getLast!.replace "?" "_query").replace "!" "_bang"
    let memo := "@" ++ String.ofList (base.toList.filter fun c => c.isAlphanum || c == '_')
    let pad1 := padOf (ind + 1)
    let value ← match f.body with
      | [.return_ e] => withReader ({ · with ind := ind + 1 }) (expr e 1)
      | b => pure s!"-> \{\n{← block b (ind + 2) true}{pad1}}.()"
    let frozen ← rt "frozen"
    return (head ++ s!"{pad1}{← rt "memo"}(self, :{memo}) \{ {frozen}({value}) }\n{pad}end\n", none)
  let body ← block f.body (ind + 1) true
  let decl := head ++ s!"{body}{pad}end\n"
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
  let (lean, more) := (Common.consumeDoc? f).getD (f.name.toString, "")
  let contract := String.join ((Common.contractLines f).map fun l => s!"{pub}# {l}\n")
  let wrapper := s!"{pub}# Lean: `{lean}`{src}{more}\n{contract}{pub}def {sig}\n{checks}{pub1}{home}.{sym.ident}({", ".intercalate ps})\n{pub}end\n"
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
  let wf ← useSymbol f.name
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
    (api : Bool := false) : String :=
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
    let impl := if inn.isEmpty then [] else
      let p := padOf depth
      [s!"{p}# The bodies of the functions above and what they use, unchecked: generated code calls them, host code should not.\n{p}module {layout.impl m.name}\n{padOf (depth + 1)}module_function\n\n" ++
        "\n".intercalate inn ++ privs1 ++ s!"{p}end\n"]
    return "\n".intercalate (ts ++ mf ++ fs ++ privs ++ impl)
  -- always `::Data`: inside `module Init`, a generated `Init::Data` module
  -- (from `Init.Data.*`, loaded first or not) would shadow the class
  let dataConst := "::Data"
  let ctx : Ctx := { module := m.name, layout, symbols, types, dataConst, mod := m, guards }
  let (body, st) := (body.run ctx).run {}
  let here := layout.modulePath m.name
  let rtReq := if st.usesRt then [relRequire here "runtime.rb"] else []
  let reqs := st.requires.toArray.qsort (fun a b => a.lt b) |>.toList.map fun mod => relRequire here (layout.modulePath mod)
  let reqs := (rtReq ++ reqs).map fun r => s!"require_relative {strLit r}\n"
  let opens := String.join (comps.mapIdx fun i c => s!"{padOf i}module {c}\n")
  let closes := String.join ((List.range depth).reverse.map fun i => s!"{padOf i}end\n")
  let header := s!"# frozen_string_literal: true\n\n# @generated by leanto from `{m.name}`. Do not edit.\n"
  header ++ (if reqs.isEmpty then "" else "\n" ++ String.join reqs) ++ "\n" ++ opens ++ body ++ closes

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

/-- All generated files: (root-relative path, contents). `root` is the module
generated (`leanto gen <root>`: Lean's library helpers go under it), `ns`
the modules of `--rb-namespace`. -/
def generate (mods : Array Module) (codecs := true) (root : Name := `Lean) (ns : List String := [])
    (api := false) : Array (String × String) := Id.run do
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
  let files := mods.map fun m => (layout.modulePath m.name, printModule m symbols types codable layout guards api)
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
  return files.push ("runtime.rb", if api then runtimeSource else runtimeCanonical) |>.push (".rubocop.yml", rubocopConfig)

end Leanto.Backend.Ruby
