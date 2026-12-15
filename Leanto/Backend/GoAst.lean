import Leanto.IR

/-!
# A Lean AST for the Go leanto emits in function bodies, and its printer

`Leanto/Backend/Go.lean` builds this tree from the Core IR (`Go.gexpr`,
`Go.gstmt`) and prints every function body from it: there is no other body
printer. `Correctness/Target/Go/` gives the tree a value semantics and proves a
checker (`Leanto.Backend.Go.Ast.chkFn`, Leanto/Backend/GoCheck.lean) sound
against the IR evaluator.

**Shape.** The tree is IR-shaped: one `GStmt` for each IR statement, one `GExpr`
for each IR expression. What a node *means* is the IR construct it stands for
(for a primitive, the IR primitive `op`); what it *looks like* is its spelling,
a Go expression template (`GoE`) whose holes are the node's children. The
spelling is the trust boundary between the IR primitive and the runtime function
or Go operator that implements it (runtime/go/rt/rt.go, Correctness/Runtime/Go*),
exactly as Rust's `Form` is; the check that the text is the tree's spelling is
`tests/go-ast` (the printed file parsed back with `go/parser` and compared with
the trees' canonical forms, `canonFn`).

**Layout** is the printer's: an `if` whose `then` never falls through is
followed by its `else`, an empty `then` is a negated condition (`negC`), a
trailing `continue` is dropped, a `match` on a list, an `Option` or an `Except`
is an `if` that binds the fields it reads (the arm's `pre`), a `match` on an
inductive is a (type) `switch`. These are spellings of one tree node; the
statements an arm's `pre` and a `twoWay` condition hold are spelling only (the
semantics binds the fields as the IR does), as Rust's arm `pre` lines are.
-/

namespace Leanto.Backend.Go

open Leanto.IR
open Lean (Name)

/-! ## Go expressions, printed as gofmt prints them -/


inductive GoE where
  /-- Identifiers, literals: printed as is. -/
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
  /-- A spelling's hole: the child of the tree node at `path` (`[i]` its child
  `i`, `[i, j]` that child's child `j`), filled in by `fill`. -/
  | hole (path : List Nat)
  /-- `l op r`, parenthesised as `bin` does once the holes are filled. -/
  | binS (op : String) (l r : GoE)
  /-- `primary x` once the holes are filled. -/
  | pri (x : GoE)
  /-- `x`; when it is a composite literal of type `ty`, without its type (an
  element of a slice literal of that element type, as `gofmt -s` writes it). -/
  | elide (ty : String) (x : GoE)
  /-- An expression that is no child of the node (a field of one, a negated
  condition), spelled in place by its own tree (`f canon ind`, Ast.spellE):
  spelling only, never checked. -/
  | tree (f : Bool → Nat → GoE)

instance : Inhabited GoE := ⟨.atom ""⟩

/-- How a `match` is written. -/
inductive Ast.GMatch where
  /-- `if cond { arm a } else { arm b }` (a list, an `Option`, an `Except`);
  `negCond` spells `!cond`. Spelling only. -/
  | twoWay (cond negCond : GoE) (a b : String)
  /-- No arms: the default's block. -/
  | block
  /-- A `switch` on the scrutinee, or a type switch binding `binder`; `rest`: the
  `case` label of the constructors no arm names (the default arm's); `invalid`:
  the `default:` panic for a value that is no Lean value (its hole `[0]` is the
  scrutinee), or none: `default:` is the default arm. -/
  | switch_ (typeSw : Bool) (binder : Option String) (rest : Option String) (invalid : Option GoE)

mutual
/-- A Go expression: the IR expression it stands for, spelled `sp` (its holes
are the node's children, in order). `var x id`: the IR local `x`, written `id`. -/
inductive Ast.GExpr where
  | var (x id : String)
  | lit (l : Lit) (sp : GoE)
  /-- A call of a user function; the children are the arguments. -/
  | call (f : Name) (sp : GoE) (args : List Ast.GExpr)
  /-- A runtime function, method or operator that implements `op`. -/
  | prim (op : IR.Prim) (sp : GoE) (args : List Ast.GExpr)
  /-- A field read; the child is the record. -/
  | field (e : Ast.GExpr) (f : String) (sp : GoE)
  /-- A structure value or a constructor; the children are the field values,
  in the IR's order. -/
  | construct (ty : Name) (ctor : String) (sp : GoE) (fs : List Ast.GField)
  /-- A function literal: the IR parameters `ps`, result `ret`, the tree `body`;
  `head` is its signature as written (`func(x rt.Nat) bool`). -/
  | lam (ps : List (String × Ty)) (ret : Ty) (body : List Ast.GStmt) (head : String)
  /-- A call of a function value; the children are `f`, then the arguments. -/
  | apply (f : Ast.GExpr) (sp : GoE) (args : List Ast.GExpr)

/-- One field of a `construct`: the IR field `f`. -/
inductive Ast.GField where
  | mk (f : String) (e : Ast.GExpr)

/-- One target of an assignment: the IR local `x`, written `id`. -/
inductive Ast.GAssign where
  | mk (x id : String) (e : Ast.GExpr)

inductive Ast.GStmt where
  /-- `id := e` (IR `let_`, or `var_` when `mut_`); `var id T` when `zero` is
  the type's text (the value is the type's zero value: `nil`, `rt.None`, ...). -/
  | let_ (x id : String) (ty : Ty) (mut_ : Bool) (zero : Option String) (e : Ast.GExpr)
  /-- `var id T` -/
  | declare (x id : String) (ty : Ty) (tyTxt : String)
  /-- `id = e`, or `a, b = e, g` -/
  | assign (ts : List Ast.GAssign)
  /-- `if c { t } else { e }`; `negC` spells `!c` (an `if` with an empty `then`
  is written with the negated condition: spelling only). -/
  | if_ (c : Ast.GExpr) (t e : List Ast.GStmt) (negC : GoE)
  /-- `for { … }` -/
  | loop (body : List Ast.GStmt)
  | continue_
  /-- `return e` -/
  | ret (e : Ast.GExpr)
  /-- `panic(rt.ErrUnreachable)`, spelled `sp` -/
  | unreachable (sp : GoE)
  /-- `match`, written as `form` says. `unreach` spells a branch no arm takes. -/
  | match_ (scrut : Ast.GExpr) (ty : Ty) (arms : List Ast.GArm) (dflt : Option (List Ast.GStmt))
      (form : Ast.GMatch) (unreach : GoE)

/-- One arm: the IR arm for constructor `ctor` binding `binds` (field, local).
`pre`: the statements the printer writes first, binding the fields the body
reads (spelling only: the semantics binds `binds` from the value); `case_` the
`case` label of a switch. -/
inductive Ast.GArm where
  | mk (ctor : String) (binds : List (String × String)) (pre : List Ast.GStmt) (case_ : String)
      (body : List Ast.GStmt)

end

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
  -- an unfilled template (never printed: `fill` resolves these first)
  | .hole _ => "?"
  | .binS op l r => render1 (bin op l r) prec1 depth
  | .pri x => render1 (primary x) prec1 depth
  | .elide _ x => render1 x prec1 depth
  | .tree _ => "?"

def render (e : GoE) (depth : Nat := 1) : String := render1 e 0 depth

/-- The canonical form of an expression: every operator in parentheses, the
source's own parentheses dropped, no layout (tests/go-ast writes the parsed
file's bodies the same way from go/ast). -/
partial def canonG : GoE → String
  | .atom s => s
  | .binary op l r => s!"({canonG l}{op}{canonG r})"
  | .paren x => canonG x
  | .unary op x => s!"({op}{canonG x})"
  | .call f as => s!"{canonG f}({",".intercalate (as.map canonG)})"
  | .sel x n => s!"{canonG x}.{n}"
  | .index x i => s!"{canonG x}[{canonG i}]"
  | .sliceFrom x lo => s!"{canonG x}[{canonG lo}:]"
  | .inst x tys => s!"{canonG x}[{",".intercalate tys}]"
  | .composite ty es => ty ++ "{" ++ ",".intercalate (es.map fun (k, v) => k ++ ":" ++ canonG v) ++ "}"
  | .sliceLit ty es => ty ++ "{" ++ ",".intercalate (es.map canonG) ++ "}"
  | .hole _ => "?"
  | .binS op l r => canonG (bin op l r)
  | .pri x => canonG (primary x)
  | .elide _ x => canonG x
  | .tree _ => "?"

def padOf (ind : Nat) : String := String.join (List.replicate ind "\t")

namespace Ast

/-! ## The tree -/


instance : Inhabited GExpr := ⟨.var "" ""⟩
instance : Inhabited GStmt := ⟨.continue_⟩

structure GFn where
  name : Name
  params : List (String × Ty)
  ret : Ty
  body : List GStmt

def GAssign.x : GAssign → String | .mk x _ _ => x
def GAssign.id : GAssign → String | .mk _ id _ => id
def GAssign.e : GAssign → GExpr | .mk _ _ e => e

/-- The children a node's spelling refers to. -/
def kidsOf : GExpr → List GExpr
  | .call _ _ as | .prim _ _ as => as
  | .field e _ _ => [e]
  | .construct _ _ _ fs => fs.map fun | .mk _ e => e
  | .apply f _ as => f :: as
  | _ => []

/-! ## Layout -/

/-- Does control never fall off the end of `b`? -/
partial def terminates (b : List GStmt) : Bool :=
  match b.getLast? with
  | some (.ret _) | some .continue_ | some (.unreachable _) | some (.loop _) => true
  | some (.if_ _ t e _) => terminates t && terminates e
  | some (.match_ _ _ arms d _ _) =>
    arms.all (fun | .mk _ _ _ _ b => terminates b) && (d.map terminates).getD true
  | _ => false

/-- Drop a `continue` that ends a loop body, also at the end of the `else`
of a final `if` whose `then` never falls through (that `else` is printed
after the `if`). -/
partial def dropTailContinue (b : List GStmt) : List GStmt :=
  match b.getLast? with
  | some .continue_ => b.dropLast
  | some (.if_ c t e n) => if terminates t && !e.isEmpty then b.dropLast ++ [.if_ c t (dropTailContinue e) n] else b
  | _ => b

/-- The arm for constructor `c`: its pre-statements and body, or the default. -/
def armOf (arms : List GArm) (dflt : Option (List GStmt)) (unreach : GoE) (c : String) : List GStmt :=
  match arms.find? (fun | .mk n .. => n == c) with
  | some (.mk _ _ pre _ b) => pre ++ b
  | none => dflt.getD [.unreachable unreach]

/-! ## The printer

`canon`: the canonical form (`canonG` for expressions), for tests/go-ast; the
layout is the same, and the test compares the two with all whitespace removed. -/

mutual
/-- The spelling of `e` with its holes filled, at indentation `ind` (the column
of the statement it is in: a function literal's body is one level in). -/
partial def spellE (canon : Bool) (ind : Nat) (e : GExpr) : GoE :=
  match e with
  | .var _ id => .atom id
  | .lam _ _ body head =>
    if canon then .atom s!"{head}\{{pBlock canon body (ind + 1)}}"
    else .atom s!"{head} \{\n{pBlock canon body (ind + 1)}{padOf ind}}"
  | .lit _ sp => fill canon ind [] sp
  | .call _ sp _ | .prim _ sp _ | .field _ _ sp | .construct _ _ sp _ | .apply _ sp _ =>
    fill canon ind (kidsOf e) sp

/-- A spelling with its holes filled from `kids`. -/
partial def fill (canon : Bool) (ind : Nat) (kids : List GExpr) : GoE → GoE
  | .hole [] => .atom "?"
  | .hole [i] => match kids[i]? with
    | some k => spellE canon ind k
    | none => .atom "?"
  | .hole (i :: p) => match kids[i]? with
    | some k => fill canon ind (kidsOf k) (.hole p)
    | none => .atom "?"
  | .binS op l r => bin op (fill canon ind kids l) (fill canon ind kids r)
  | .pri x => primary (fill canon ind kids x)
  | .elide ty x => match fill canon ind kids x with
    | .composite t fs => if t == ty then .composite "" fs else .composite t fs
    | g => g
  | .atom s => .atom s
  | .call f as => .call (fill canon ind kids f) (as.map (fill canon ind kids))
  | .sel x n => .sel (fill canon ind kids x) n
  | .index x i => .index (fill canon ind kids x) (fill canon ind kids i)
  | .sliceFrom x lo => .sliceFrom (fill canon ind kids x) (fill canon ind kids lo)
  | .inst x tys => .inst (fill canon ind kids x) tys
  | .unary op x => .unary op (fill canon ind kids x)
  | .binary op l r => .binary op (fill canon ind kids l) (fill canon ind kids r)
  | .paren x => .paren (fill canon ind kids x)
  | .composite ty es => .composite ty (es.map fun (k, v) => (k, fill canon ind kids v))
  | .sliceLit ty es => .sliceLit ty (es.map (fill canon ind kids))
  | .tree f => f canon ind

/-- A filled spelling as text. -/
partial def rG (canon : Bool) (g : GoE) (depth : Nat := 1) : String :=
  if canon then canonG g else render g depth

/-- An expression as text. -/
partial def rE (canon : Bool) (ind : Nat) (e : GExpr) (depth : Nat := 1) : String :=
  let g := spellE canon ind e
  if canon then canonG g else render g depth

partial def pBlock (canon : Bool) (b : List GStmt) (ind : Nat) : String :=
  String.join (b.map (pStmt canon · ind))

/-- `if`; when the `then` branch never falls through, the `else` branch
follows the `if` instead of nesting (Go's early-return style). -/
partial def pIf (canon : Bool) (c negC : GoE) (t e : List GStmt) (ind : Nat) : String :=
  let pad := padOf ind
  if t.isEmpty && e.isEmpty then "" else
  if t.isEmpty then s!"{pad}{pIfChain canon negC e ind}\n" else
  let head := s!"{pad}{pIfChain canon c t ind}"
  if e.isEmpty then head ++ "\n"
  else if terminates t then head ++ "\n" ++ pBlock canon e ind
  else head ++ pElseChain canon e ind ++ "\n"

partial def pIfChain (canon : Bool) (c : GoE) (t : List GStmt) (ind : Nat) : String :=
  s!"if {rG canon (fill canon ind [] c)} \{\n{pBlock canon t (ind + 1)}{padOf ind}}"

partial def pElseChain (canon : Bool) (e : List GStmt) (ind : Nat) : String :=
  match e with
  | [.if_ c2 t2 e2 _] =>
    if t2.isEmpty then s!" else \{\n{pBlock canon e (ind + 1)}{padOf ind}}" else
    let head := s!" else {pIfChain canon (.tree fun cn i => spellE cn i c2) t2 ind}"
    if e2.isEmpty then head else head ++ pElseChain canon e2 ind
  | _ => s!" else \{\n{pBlock canon e (ind + 1)}{padOf ind}}"

partial def pStmt (canon : Bool) (s : GStmt) (ind : Nat) : String :=
  let pad := padOf ind
  match s with
  | .let_ _ id _ _ (some tyTxt) _ => s!"{pad}var {id} {tyTxt}\n"
  | .let_ _ id _ _ none e => s!"{pad}{id} := {rE canon ind e}\n"
  | .declare _ id _ tyTxt => s!"{pad}var {id} {tyTxt}\n"
  | .assign [t] => s!"{pad}{t.id} = {rE canon ind t.e}\n"
  | .assign ts =>
    s!"{pad}{", ".intercalate (ts.map (·.id))} = {", ".intercalate (ts.map fun t => rE canon ind t.e 2)}\n"
  | .continue_ => s!"{pad}continue\n"
  | .ret e => s!"{pad}return {rE canon ind e}\n"
  | .unreachable sp => s!"{pad}{if canon then canonG sp else render sp}\n"
  | .loop b => s!"{pad}for \{\n{pBlock canon (dropTailContinue b) (ind + 1)}{pad}}\n"
  | .if_ c t e n => pIf canon (.tree fun cn i => spellE cn i c) n t e ind
  | .match_ sc _ arms dflt form unreach =>
    match form with
    | .twoWay cond negCond a b =>
      pIf canon cond negCond (armOf arms dflt unreach a) (armOf arms dflt unreach b) ind
    | .block => pBlock canon (dflt.getD [.unreachable unreach]) ind
    | .switch_ typeSw binder rest invalid =>
      let x := spellE canon ind sc
      let xs (g : GoE) := if canon then canonG g else render g
      let head := match typeSw, binder with
        | false, _ => s!"switch {xs x} \{\n"
        | true, some b => s!"switch {b} := {xs (primary x)}.(type) \{\n"
        | true, none => s!"switch {xs (primary x)}.(type) \{\n"
      let cases := String.join (arms.map fun
        | .mk _ _ pre c b => s!"{pad}case {c}:\n{pBlock canon (pre ++ b) (ind + 1)}")
      let restArm := match rest, dflt with
        | some r, some b => s!"{pad}case {r}:\n{pBlock canon b (ind + 1)}"
        | _, _ => ""
      let dfltArm := match invalid with
        | some p => s!"{pad}default:\n{pad}\t{xs (fill canon ind [sc] p)}\n"
        | none => s!"{pad}default:\n{pBlock canon (dflt.getD [.unreachable unreach]) (ind + 1)}"
      pad ++ head ++ cases ++ restArm ++ dfltArm ++ s!"{pad}}\n"
end

/-- The body of a function, at one tab. -/
def bodyText (b : List GStmt) : String := pBlock false b 1

/-- The canonical form of a body (tests/go-ast): all whitespace removed. -/
def canonFn (b : List GStmt) : String :=
  String.ofList ((pBlock true b 1).toList.filter fun c => !c.isWhitespace)

end Ast

end Leanto.Backend.Go
