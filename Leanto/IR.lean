import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Core IR

leanto's language-neutral intermediate form (plan.md §3.2). Typed and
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
  | uint (bits : Nat)
  | list (t : Ty) | array (t : Ty) | option (t : Ty)
  | except (e a : Ty)
  | prod (a b : Ty)
  | fn (args : List Ty) (ret : Ty)
  /-- A user structure or inductive, applied to type arguments. -/
  | named (n : Name) (args : List Ty)
  /-- A type parameter. -/
  | var (n : String)
  deriving Inhabited, BEq, Repr

inductive Lit where
  | nat (n : Nat)
  | str (s : String)
  | bool (b : Bool)
  | unit
  deriving Inhabited, BEq, Repr

structure Field where
  name : String
  ty : Ty
  deriving Inhabited, BEq, Repr

structure Ctor where
  name : String
  fields : List Field
  deriving Inhabited, BEq, Repr

inductive TypeDecl where
  | struct (n : Name) (params : List String) (fields : List Field)
  /-- An inductive whose constructors carry no fields. -/
  | enum (n : Name) (ctors : List String)
  | union (n : Name) (params : List String) (ctors : List Ctor)
  deriving Inhabited, BEq, Repr

def TypeDecl.name : TypeDecl → Name
  | .struct n .. | .enum n .. | .union n .. => n

mutual
inductive Expr where
  | var (n : String)
  | lit (l : Lit)
  /-- Call of a user function. -/
  | call (f : Name) (args : List Expr)
  /-- Call of a runtime primitive (`nat_add`, `list_foldl`, …). -/
  | prim (op : String) (args : List Expr)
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
  deriving Inhabited

/-- Everything generated from one Lean module. -/
structure Module where
  name : Name
  types : List TypeDecl
  fns : List FnDecl
  deriving Inhabited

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

/-! ## Inlining single-use temporaries

LCNF names every intermediate value. A compiler temporary (`_x.35`) used
exactly once is substituted into its use, which turns `let t1 = a * b; let
t2 = acc + t1; return t2` into `return acc + a * b`. Values are pure, so this
never changes meaning; a use inside a lambda counts as many uses, so work is
never moved into a function that may run repeatedly. -/

/-- Names bound in `b`, not looking into nested lambdas. -/
partial def boundIn (b : List Stmt) : Std.HashSet String :=
  b.foldl (init := {}) fun acc st => match st with
    | .let_ n .. | .declare n _ => acc.insert n
    | .match_ _ _ arms d =>
      let acc := arms.foldl (fun acc arm => match arm with
        | .mk _ bs b => (bs.foldl (fun a (_, l) => a.insert l) acc).union (boundIn b)) acc
      match d with | some b => acc.union (boundIn b) | none => acc
    | .if_ _ t e => (acc.union (boundIn t)).union (boundIn e)
    | .loop b => acc.union (boundIn b)
    | _ => acc

/- Use counts. `scope` holds the names bound inside the innermost enclosing
lambda or loop (`none` at top level); a use of a name bound outside it counts 2. -/
mutual
partial def countExpr (scope : Option (Std.HashSet String)) (m : Std.HashMap String Nat) :
    Expr → Std.HashMap String Nat
  | .var n =>
    let w := match scope with | some sc => if sc.contains n then 1 else 2 | none => 1
    m.insert n (m.getD n 0 + w)
  | .lit _ => m
  | .call _ as | .prim _ as => as.foldl (countExpr scope) m
  | .apply f as => as.foldl (countExpr scope) (countExpr scope m f)
  | .field e _ => countExpr scope m e
  | .construct _ _ as => as.foldl (fun m (_, e) => countExpr scope m e) m
  | .lambda ps _ b => countBlock (some ((boundIn b).insertMany (ps.map (·.1)))) m b

partial def countStmt (scope : Option (Std.HashSet String)) (m : Std.HashMap String Nat) :
    Stmt → Std.HashMap String Nat
  | .let_ _ _ e => countExpr scope m e
  | .declare .. | .continue_ | .unreachable_ => m
  | .assign ts => ts.foldl (fun m (_, e) => countExpr scope m e) m
  | .match_ s _ arms d =>
    let m := arms.foldl (fun m arm => match arm with | .mk _ _ b => countBlock scope m b) (countExpr scope m s)
    match d with | some b => countBlock scope m b | none => m
  | .if_ c t e => countBlock scope (countBlock scope (countExpr scope m c) t) e
  | .loop b => countBlock (some (boundIn b)) m b
  | .return_ e => countExpr scope m e

partial def countBlock (scope : Option (Std.HashSet String)) (m : Std.HashMap String Nat)
    (b : List Stmt) : Std.HashMap String Nat :=
  b.foldl (countStmt scope) m
end

/-- Local simplifications of primitive calls. -/
def peephole : String → List Expr → Expr
  -- `if b` reaches LCNF as `Bool.decEq b true`
  | "bool_eq", [x, .lit (.bool true)] | "bool_eq", [.lit (.bool true), x] => x
  | "bool_eq", [x, .lit (.bool false)] | "bool_eq", [.lit (.bool false), x] => .prim "bool_not" [x]
  | op, as => .prim op as

mutual
partial def substExpr (inl : Std.HashSet String) (s : Std.HashMap String Expr) : Expr → Expr
  | .var n => s.getD n (.var n)
  | .lit l => .lit l
  | .call f as => .call f (as.map (substExpr inl s))
  | .prim op as => peephole op (as.map (substExpr inl s))
  | .apply f as => .apply (substExpr inl s f) (as.map (substExpr inl s))
  | .field e f => .field (substExpr inl s e) f
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, substExpr inl s e))
  | .lambda ps r b => .lambda ps r (substBlock inl s b)

/-- `inl`: the temporaries to inline. -/
partial def substBlock (inl : Std.HashSet String) (s : Std.HashMap String Expr) :
    List Stmt → List Stmt
  | [] => []
  | .let_ n t e :: rest =>
    let e := substExpr inl s e
    if inl.contains n then substBlock inl (s.insert n e) rest
    else .let_ n t e :: substBlock inl s rest
  | st :: rest =>
    let st := match st with
      | .assign ts => .assign (ts.map fun (n, e) => (n, substExpr inl s e))
      | .match_ sc t arms d => .match_ (substExpr inl s sc) t
          (arms.map fun | .mk c bs b => .mk c bs (substBlock inl s b))
          (d.map (substBlock inl s))
      | .if_ c t e => .if_ (substExpr inl s c) (substBlock inl s t) (substBlock inl s e)
      | .loop b => .loop (substBlock inl s b)
      | .return_ e => .return_ (substExpr inl s e)
      | st => st
    st :: substBlock inl s rest
end

/-- Inline the temporaries in `temps` that are used exactly once. -/
def inlineTemps (temps : Std.HashSet String) (body : List Stmt) : List Stmt :=
  let counts := countBlock none {} body
  let inl := temps.fold (init := {}) fun acc n => if counts.getD n 0 == 1 then acc.insert n else acc
  substBlock inl {} body

/-! ## JSON (`leanto dump-ir`) -/

private def obj (tag : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("k", Json.str tag) :: fields)

partial def Ty.toJson : Ty → Json
  | .nat => "nat" | .int => "int" | .bool => "bool" | .string => "string" | .unit => "unit"
  | .uint b => obj "uint" [("bits", b)]
  | .list t => obj "list" [("of", t.toJson)]
  | .array t => obj "array" [("of", t.toJson)]
  | .option t => obj "option" [("of", t.toJson)]
  | .except e a => obj "except" [("error", e.toJson), ("ok", a.toJson)]
  | .prod a b => obj "prod" [("fst", a.toJson), ("snd", b.toJson)]
  | .fn as r => obj "fn" [("args", .arr (as.map Ty.toJson).toArray), ("ret", r.toJson)]
  | .named n as => obj "named" [("name", n.toString), ("args", .arr (as.map Ty.toJson).toArray)]
  | .var n => obj "var" [("name", n)]

instance : ToJson Ty := ⟨Ty.toJson⟩

instance : ToJson Lit where
  toJson
    | .nat n => obj "nat" [("value", toString n)]
    | .str s => obj "str" [("value", s)]
    | .bool b => obj "bool" [("value", b)]
    | .unit => obj "unit" []

instance : ToJson Field := ⟨fun f => Json.mkObj [("name", f.name), ("ty", toJson f.ty)]⟩

instance : ToJson TypeDecl where
  toJson
    | .struct n ps fs => obj "struct" [("name", n.toString), ("params", toJson ps), ("fields", toJson fs)]
    | .enum n cs => obj "enum" [("name", n.toString), ("ctors", toJson cs)]
    | .union n ps cs => obj "union" [("name", n.toString), ("params", toJson ps),
        ("ctors", .arr (cs.map fun c => Json.mkObj [("name", c.name), ("fields", toJson c.fields)]).toArray)]

private def params (ps : List (String × Ty)) : Json :=
  .arr (ps.map fun (n, t) => Json.mkObj [("name", n), ("ty", toJson t)]).toArray

mutual
partial def Expr.toJson : Expr → Json
  | .var n => obj "var" [("name", n)]
  | .lit l => obj "lit" [("lit", toJson l)]
  | .call f as => obj "call" [("fn", f.toString), ("args", .arr (as.map Expr.toJson).toArray)]
  | .prim op as => obj "prim" [("op", op), ("args", .arr (as.map Expr.toJson).toArray)]
  | .apply f as => obj "apply" [("fn", f.toJson), ("args", .arr (as.map Expr.toJson).toArray)]
  | .field e f => obj "field" [("of", e.toJson), ("field", f)]
  | .construct t c as => obj "construct" [("ty", t.toString), ("ctor", c),
      ("args", Json.mkObj (as.map fun (n, e) => (n, e.toJson)))]
  | .lambda ps r b => obj "lambda" [("params", params ps), ("ret", toJson r), ("body", blockToJson b)]

partial def Stmt.toJson : Stmt → Json
  | .let_ n t e => obj "let" [("name", n), ("ty", toJson t), ("value", e.toJson)]
  | .declare n t => obj "declare" [("name", n), ("ty", toJson t)]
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
  toJson m := Json.mkObj [("module", m.name.toString), ("types", toJson m.types), ("fns", toJson m.fns)]

end Leanto.IR
