import Leanto.IR

/-!
# A Lean AST for the Rust leanto emits in function bodies, and its printer

`Leanto/Backend/Rust.lean` builds this tree from the Core IR (`buildBody`),
`Correctness/Target/Rust/` gives it a value semantics and proves a checker
(`Leanto.Backend.Rust.Ast.chkBlock`) sound against the IR evaluator, and the
printer below turns it into text. The printer is deliberately dumb: it adds
parentheses by operator precedence, indentation, and line breaks, and never
looks at a type or at what a primitive means.

**Shape.** The tree is IR-shaped: one `RStmt` for each IR statement (plus the
two sugars Rust has, `x += k` and a tail expression), one `RExpr` for each IR
expression, wrapped in the decorations Rust adds (`.clone()`, `&`, `*`). What
an operation *means* is carried by the IR primitive it implements (`op`), what
it *looks like* by its `Form`: the spelling is the trust boundary between the
Lean primitive and the runtime function that implements it (`runtime/rs/rt.rs`,
Correctness/Runtime), and the check that the text is the tree's spelling is
`tests/rs-ast` (the text parsed back with `syn`).
-/

namespace Leanto.Backend.Rust.Ast

open Leanto.IR
open Lean (Name)

/-- How a primitive is written. Every form prints all of its arguments, in
order. The numbers are leanto's precedence levels (`Rust.paren`): a call or
a path is 19, a unary operator 17, `*` 15, `+` 14, comparisons 9. -/
inductive Form where
  /-- `a sym b`: its own precedence, and the least precedence each operand
  may have without parentheses. -/
  | infix (sym : String) (own lmin rmin : Nat)
  /-- `a.name(b, …)` -/
  | method (name : String)
  /-- `path(a, b, …)` -/
  | func (path : String)
  /-- `a as ty` -/
  | cast (ty : String)
  /-- `sym a` -/
  | prefix (sym : String)
  /-- `a` followed by `sfx` (`.0`, `.len()`, `[i]` is `index`) -/
  | postfix (sfx : String)
  /-- `a[b]` -/
  | index
  deriving Inhabited, BEq, Repr

mutual
/-- A Rust expression. `var x id`: the IR local `x`, written `id`. -/
inductive RExpr where
  | var (x id : String)
  /-- A literal: `l` is its value, `txt` how it is written, `prec` its level. -/
  | lit (l : Lit) (txt : String) (prec : Nat)
  /-- `e.clone()`: a value is immutable, so a clone denotes the value itself. -/
  | clone (e : RExpr)
  /-- `&e` -/
  | borrow (e : RExpr)
  /-- `*e` -/
  | deref (e : RExpr)
  /-- A call of a user function, written `id(args)`. -/
  | call (f : Name) (id : String) (args : List RExpr)
  /-- A runtime function, method or operator that implements `op`. -/
  | prim (op : IR.Prim) (form : Form) (args : List RExpr)
  /-- A field read: `e.txt`; `f` is the IR field. -/
  | field (e : RExpr) (f : String) (txt : String)
end

/-- A tuple of names and the expressions they are assigned: `(a, b) = (e, g)`. -/
structure RAssign where
  x : String
  id : String
  e : RExpr

mutual
inductive RStmt where
  /-- `let [mut] id[: T] = e;` -/
  | let_ (x id : String) (ty : Ty) (mut_ : Bool) (annot : String) (e : RExpr)
  /-- `let [mut] id: T;` -/
  | declare (x id : String) (ty : Ty) (mut_ : Bool) (tyTxt : String)
  /-- `id = e;`, or `(a, b) = (e, g);` -/
  | assign (ts : List RAssign)
  /-- `id += k;`, the index step: `id = id + k` -/
  | addAssign (x id : String) (k : RExpr)
  /-- `if c { t } else { e }`; `tail`: the branches are the function's value. -/
  | if_ (tail : Bool) (c : RExpr) (t e : List RStmt)
  | loop (body : List RStmt)
  | continue_
  /-- `return e;`, or `e` when `tail`. -/
  | ret (tail : Bool) (e : RExpr)
  /-- `unreachable!()` -/
  | unreachable (tail : Bool)
end

structure RFn where
  name : Name
  params : List (String × Ty)
  ret : Ty
  body : List RStmt

/-! ## The printer -/

def padOf (ind : Nat) : String := String.join (List.replicate ind "    ")

def paren (p min : Nat) (s : String) : String := if p < min then s!"({s})" else s

mutual
/-- The text of an expression and its precedence level. -/
partial def pE : RExpr → String × Nat
  | .var _ id => (id, 19)
  | .lit _ txt p => (txt, p)
  | .clone e => let (s, p) := pE e; (s!"{paren p 19 s}.clone()", 19)
  | .borrow e => let (s, p) := pE e; (s!"&{paren p 17 s}", 17)
  | .deref e => let (s, p) := pE e; (s!"*{paren p 17 s}", 17)
  | .call _ id as => (s!"{id}({", ".intercalate (pEs as)})", 19)
  | .prim _ form as =>
    match form, as with
    | .infix sym own lmin rmin, [a, b] =>
      let (sa, pa) := pE a
      let (sb, pb) := pE b
      (s!"{paren pa lmin sa} {sym} {paren pb rmin sb}", own)
    | .method name, r :: rest =>
      let (s, p) := pE r
      (s!"{paren p 19 s}.{name}({", ".intercalate (pEs rest)})", 19)
    | .func path, as => (s!"{path}({", ".intercalate (pEs as)})", 19)
    | .cast ty, [a] => (s!"{(pE a).1} as {ty}", 19)
    | .prefix sym, [a] =>
      let (s, p) := pE a
      let s := paren p 17 s
      (s!"{sym}{if s.startsWith sym then s!"({s})" else s}", 17)
    | .postfix sfx, [a] => let (s, p) := pE a; (s!"{paren p 19 s}{sfx}", 19)
    | .index, [a, i] => let (s, p) := pE a; (s!"{paren p 19 s}[{(pE i).1}]", 19)
    | _, _ => ("?", 19)
  | .field e _ txt => let (s, p) := pE e; (s!"{paren p 19 s}.{txt}", 19)

partial def pEs : List RExpr → List String
  | [] => []
  | e :: es => (pE e).1 :: pEs es
end

def exprText (e : RExpr) : String := (pE e).1

mutual
/-- A branch of an `if`: `{ s }` when it is one tail value that fits on a
line, else the lines of its statements, one level in. -/
partial def pBlockBody (b : List RStmt) (ind : Nat) : String :=
  match b with
  | [.ret true e] =>
    let s := exprText e
    if !s.contains '\n' && s.length ≤ 60 then s!"\{ {s} }"
    else s!"\{\n{pBlock b (ind + 1)}{padOf ind}}"
  | _ => s!"\{\n{pBlock b (ind + 1)}{padOf ind}}"

/-- An `if` as text starting at the current column. -/
partial def pIf (c : RExpr) (t e : List RStmt) (ind : Nat) : String :=
  let tb := pBlockBody t ind
  if e.isEmpty then s!"if {exprText c} {tb}"
  else match e with
    | [.if_ _ c2 t2 e2] => s!"if {exprText c} {tb} else {pIf c2 t2 e2 ind}"
    | _ => s!"if {exprText c} {tb} else {pBlockBody e ind}"

partial def pStmt (s : RStmt) (ind : Nat) : String :=
  let pad := padOf ind
  match s with
  | .let_ _ id _ m annot e => s!"{pad}let {if m then "mut " else ""}{id}{annot} = {exprText e};\n"
  | .declare _ id _ m tyTxt => s!"{pad}let {if m then "mut " else ""}{id}: {tyTxt};\n"
  | .assign [t] => s!"{pad}{t.id} = {exprText t.e};\n"
  | .assign ts =>
    s!"{pad}({", ".intercalate (ts.map (·.id))}) = ({", ".intercalate (ts.map (exprText ·.e))});\n"
  | .addAssign _ id k => s!"{pad}{id} += {exprText k};\n"
  | .if_ _ c t e => s!"{pad}{pIf c t e ind}\n"
  | .loop b => s!"{pad}loop \{\n{pBlock b (ind + 1)}{pad}}\n"
  | .continue_ => s!"{pad}continue;\n"
  | .ret true e => s!"{pad}{exprText e}\n"
  | .ret false e => s!"{pad}return {exprText e};\n"
  | .unreachable true => s!"{pad}unreachable!()\n"
  | .unreachable false => s!"{pad}unreachable!();\n"

partial def pBlock (b : List RStmt) (ind : Nat) : String :=
  String.join (b.map (pStmt · ind))
end

end Leanto.Backend.Rust.Ast
