import Leanto.IR

/-!
# A Lean AST for the Python leanto emits in function bodies, and its printer

`Leanto/Backend/Python.lean` builds this tree from the Core IR and prints every
function body from it: there is no other body printer. A form the tree has no
node for is refused with a location and a reason. `Correctness/Target/Py/`
gives the tree a value semantics and proves its checker
(`Leanto.Backend.Python.Ast.chkFn`, Leanto/Backend/PyCheck.lean) sound against
the IR evaluator.

**Shape** (Go's, Leanto/Backend/GoAst.lean). The tree is IR-shaped: one `PStmt`
for each IR statement, one `PExpr` for each IR expression. What a node *means*
is the IR construct it stands for (for a primitive, the IR primitive `op`); what
it *looks like* is its spelling, a template (`PyE`) whose holes are the node's
children, each parenthesised below the precedence the template asks for. The
spelling is the trust boundary between the IR primitive and the runtime
function or Python operator that implements it (runtime/py/leanto_rt,
Correctness/Runtime/Python*.lean). That the text is the tree's spelling is
tests/py-ast's check: the generated files parsed back with Python's own parser
(the `ast` module) give the same syntax trees as the canonical form (`canon`:
every hole parenthesised), so no precedence the printer relied on regroups an
expression.

**Layout** is the printer's: an `if` with an empty `then` is written with the
negated condition (`negC`), an `else` holding only an `if` is an `elif`, a
`match` on a list or an `Option` is an `if` whose arm binds the fields its body
reads first (the arm's `pre`: spelling only, the semantics binds the fields as
the IR does), one on a user type a `match` statement. A function value is a
`lambda` when its body is one expression, else a local `def` printed before the
statement that makes it (`LamForm`); its captured loop locals are default
arguments, fixed when it is made.

Precedences (tightest first): atom 17, call/attribute/subscript 16, `**` 14,
unary `-`/`~` 13, `* // %` 12, `+ -` 11, `<< >>` 10, `&` 9, `^` 8, `|` 7,
comparisons 6, `not` 5, `and` 4, `or` 3, `x if c else y` 2, `lambda` 1.
-/

namespace Leanto.Backend.Python

open Leanto.IR
open Lean (Name)

/-- A spelling: Python text with holes for the node's children. -/
inductive PyE where
  /-- Text, printed as is. -/
  | atom (s : String)
  /-- The child at `path` (`[i]` child `i`, `[i, j]` that child's child `j`),
  parenthesised when it binds looser than `p`. -/
  | hole (path : List Nat) (p : Nat)
  /-- The parts one after the other; the whole binds at `p`. -/
  | cat (parts : List PyE) (p : Nat)
  /-- The child at `path` itself, at its own precedence (a primitive that is
  no code; `-(-a)` is `a`). -/
  | same (path : List Nat)
  deriving Inhabited, BEq, Repr

namespace PyE

/-- `l op r` at precedence `p`, left-associative: the right operand binds tighter. -/
def bin (op : String) (p : Nat) : PyE := .cat [.hole [0] p, .atom s!" {op} ", .hole [1] (p + 1)] p

/-- A comparison: operands tighter than comparisons (Python chains them). -/
def cmp (op : String) : PyE := .cat [.hole [0] 7, .atom s!" {op} ", .hole [1] 7] 6

/-- `f(a, b, …)` over the children `0 .. n-1` (or `from ..`). -/
def callN (f : String) (n : Nat) (from_ : Nat := 0) : PyE :=
  let args := (List.range n).map fun i => PyE.hole [from_ + i] 1
  .cat ([.atom s!"{f}("] ++ (args.intersperse (.atom ", ")) ++ [.atom ")"]) 16

end PyE

/-- How a function value is written. -/
inductive LamForm where
  /-- `lambda a, b: e` (its body is `[return e]`); `head` is `lambda a, b`. -/
  | inline (head : String)
  /-- A local `def`, printed before the statement that makes it (or as that
  statement, for `let f := fun …`); the value is spelled `name`. `sig` is the
  `def` line: the parameters, the captured loop locals as defaults, the result. -/
  | def_ (name sig : String)
  /-- `fun x y => f x y`, spelled as `f` itself. -/
  | ref (name : String)
  deriving Inhabited, BEq, Repr

namespace Ast

mutual
/-- A Python expression: the IR expression it stands for, spelled `sp` (its
holes are the node's children, in order). `var x id`: the IR local `x`, written `id`. -/
inductive PExpr where
  | var (x id : String)
  | lit (l : Lit) (sp : PyE)
  /-- A call of a user function; the children are the arguments. -/
  | call (f : Name) (sp : PyE) (args : List PExpr)
  /-- A runtime function, method or operator that implements `op`. `ak`: for each
  argument, the kind of sequence the spelling was chosen for (`some true` an array,
  `some false` a list, `none` either: the printer's `kindOf`), which the checker
  requires the argument to have. -/
  | prim (op : IR.Prim) (sp : PyE) (ak : List (Option Bool)) (args : List PExpr)
  /-- A field read; the child is the record. -/
  | field (e : PExpr) (f : String) (sp : PyE)
  /-- A structure value or a constructor; the children are the field values,
  in the IR's order. -/
  | construct (ty : Name) (ctor : String) (sp : PyE) (fs : List PField)
  /-- A function value: the IR parameters `ps`, result `ret`, the tree `body`. -/
  | lam (ps : List (String × Ty)) (ret : Ty) (body : List PStmt) (form : LamForm)
  /-- A call of a function value; the children are `f`, then the arguments. -/
  | apply (f : PExpr) (sp : PyE) (args : List PExpr)
  /-- `e` where a value of type `ty` is bound (a `let`, a `var`, an argument, a
  `return`): the IR converts a list to an array there and back (`Eval.coerce`),
  and so does the spelling (`rt.as_list`, `rt.list_of`, ...); the child is `e`. -/
  | coerce (ty : Ty) (sp : PyE) (e : PExpr)

/-- One field of a `construct`: the IR field `f`. -/
inductive PField where
  | mk (f : String) (e : PExpr)

/-- One target of an assignment: the IR local `x`, written `id`. -/
inductive PAssign where
  | mk (x id : String) (e : PExpr)

inductive PStmt where
  /-- `id = e`, or `id: T = e` with `annot` the annotation (IR `let_`; `var_`
  when `mut_`). A `let` of a `def_` function value is the `def` itself. -/
  | let_ (x id : String) (ty : Ty) (mut_ : Bool) (annot : Option String) (e : PExpr)
  /-- `id: T` -/
  | declare (x id : String) (ty : Ty) (annot : String)
  /-- `id = e`, or `a, b = e, g` -/
  | assign (ts : List PAssign)
  /-- `if c: t else: e`; `negC` spells `not c` (an `if` with an empty `then`
  is written with the negated condition: spelling only). -/
  | if_ (c : PExpr) (t e : List PStmt) (negC : PyE)
  /-- `while True:` -/
  | loop (body : List PStmt)
  | continue_
  /-- `return e` -/
  | ret (e : PExpr)
  /-- `rt.unreachable()`, spelled `sp` -/
  | unreachable (sp : PyE)
  /-- `match`, written as `form` says. `unreach` spells a branch no arm takes. -/
  | match_ (scrut : PExpr) (ty : Ty) (arms : List PArm) (dflt : Option (List PStmt))
      (form : PMatch) (unreach : PyE)

/-- One arm: the IR arm for constructor `ctor` binding `binds` (field, local).
`pre`: the lines the printer writes first, binding the fields the body reads
(spelling only: the semantics binds `binds` from the value; each is a local
and its access, a template whose hole `[0]` is the scrutinee); `case_`: the
`case` pattern of a `match` statement. -/
inductive PArm where
  | mk (ctor : String) (binds : List (String × String)) (pre : List (String × PyE)) (case_ : String)
      (body : List PStmt)

/-- How a `match` is written. -/
inductive PMatch where
  /-- `if cond: arm a else: arm b` (a list, an `Option`); `cond` and `negCond`
  are templates whose hole `[0]` is the scrutinee. -/
  | twoWay (cond negCond : PyE) (a b : String)
  /-- No arms: the default's block. -/
  | block
  /-- `match x:` with a `case` per arm; then `case _:` for the default, or
  for a value that is no Lean value (`invalid`, a statement template whose
  hole `[0]` is the scrutinee), or none. -/
  | stmt (invalid : Option PyE)
end

instance : Inhabited PExpr := ⟨.var "" ""⟩
instance : Inhabited PStmt := ⟨.continue_⟩

structure PFn where
  name : Name
  params : List (String × Ty)
  ret : Ty
  body : List PStmt

def PAssign.x : PAssign → String | .mk x _ _ => x
def PAssign.id : PAssign → String | .mk _ id _ => id
def PAssign.e : PAssign → PExpr | .mk _ _ e => e

/-- The children a node's spelling refers to. -/
def kidsOf : PExpr → List PExpr
  | .call _ _ as | .prim _ _ _ as => as
  | .field e _ _ => [e]
  | .construct _ _ _ fs => fs.map fun | .mk _ e => e
  | .apply f _ as => f :: as
  | .coerce _ _ e => [e]
  | _ => []

/-! ## The printer

`canon`: the canonical form, every hole in parentheses (tests/py-ast parses both
and compares the syntax trees, which drop parentheses). -/

def padOf (ind : Nat) : String := String.join (List.replicate ind "    ")

def paren (canon : Bool) (s : String) (q p : Nat) : String :=
  if canon || q < p then s!"({s})" else s

/-- Is `b` `return True` (or `return False`)? -/
def retBool (b : List PStmt) (v : Bool) : Bool :=
  match b with
  | [.ret (.lit (.bool w) _)] => v == w
  | _ => false

mutual
/-- An expression's text and precedence, at indentation `ind` (of the
statement it is in). -/
partial def rE (canon : Bool) (ind : Nat) (e : PExpr) : String × Nat :=
  match e with
  | .var _ id => (id, 17)
  | .lam _ _ body form =>
    match form with
    | .inline head =>
      match body with
      | [.ret b] => let (s, q) := rE canon ind b; (s!"{head}: {paren canon s q 1}", 1)
      | _ => ("?", 17)
    | .def_ name _ | .ref name => (name, 17)
  | .lit _ sp => fill canon ind [] sp
  | .call _ sp _ | .prim _ sp _ _ | .field _ _ sp | .construct _ _ sp _ | .apply _ sp _
  | .coerce _ sp _ => fill canon ind (kidsOf e) sp

/-- A spelling with its holes filled from `kids`. -/
partial def fill (canon : Bool) (ind : Nat) (kids : List PExpr) : PyE → String × Nat
  | .atom s => (s, 17)
  | .same path => (hole canon ind kids path).getD ("?", 17)
  | .hole path p =>
    match hole canon ind kids path with
    | some (s, q) => (paren canon s q p, 17)
    | none => ("?", 17)
  | .cat parts p =>
    (String.join (parts.map fun x => match x with
      | .hole path q => match hole canon ind kids path with
        | some (s, r) => paren canon s r q
        | none => "?"
      | x => (fill canon ind kids x).1), p)

/-- The child at `path`, as text and precedence. -/
partial def hole (canon : Bool) (ind : Nat) (kids : List PExpr) : List Nat → Option (String × Nat)
  | [] => none
  | [i] => kids[i]?.map (rE canon ind)
  | i :: p => kids[i]?.bind fun k => hole canon ind (kidsOf k) p

/-- An expression as text, parenthesised below precedence `p`. -/
partial def eT (canon : Bool) (ind : Nat) (e : PExpr) (p : Nat := 0) : String :=
  let (s, q) := rE canon ind e
  paren canon s q p

/-- The local `def`s an expression's function values need, printed before the
statement (in the order the expression makes them). -/
partial def hoisted (canon : Bool) (ind : Nat) (e : PExpr) : String :=
  match e with
  | .lam _ _ body (.def_ _ sig) => s!"{padOf ind}{sig}\n{pBlock canon body (ind + 1)}"
  | .lam _ _ [.ret b] (.inline _) => hoisted canon ind b
  | .lam .. => ""
  | e => String.join ((kidsOf e).map (hoisted canon ind))

partial def pBlock (canon : Bool) (b : List PStmt) (ind : Nat) : String :=
  if b.isEmpty then s!"{padOf ind}pass\n" else String.join (b.map (pStmt canon · ind))

/-- The arm's binding lines and body. -/
partial def pArm (canon : Bool) (scrut : PExpr) (pre : List (String × PyE)) (body : List PStmt) (ind : Nat) : String :=
  String.join (pre.map fun (l, sp) => s!"{padOf ind}{l} = {(fill canon ind [scrut] sp).1}\n") ++
    pBlock canon body ind

/-- The arm for constructor `c`: its binding lines and body, or the default. -/
partial def armText (canon : Bool) (scrut : PExpr) (arms : List PArm) (dflt : Option (List PStmt))
    (unreach : PyE) (c : String) (ind : Nat) : String :=
  match arms.find? (fun | .mk n .. => n == c) with
  | some (.mk _ _ pre _ b) => pArm canon scrut pre b ind
  | none => match dflt with
    | some b => pBlock canon b ind
    | none => s!"{padOf ind}{(fill canon ind [] unreach).1}\n"

/-- The `if`/`elif` branches of an `if` whose `else` is one `if` (with a `then`,
and a condition needing no local `def`), and the final `else`. -/
partial def chainOf (c : PExpr) (t e : List PStmt) : List (PExpr × List PStmt) × List PStmt :=
  match e with
  | [.if_ c2 t2 e2 _] =>
    if t2.isEmpty || !(hoisted false 0 c2).isEmpty then ([(c, t)], e)
    else let (bs, r) := chainOf c2 t2 e2; ((c, t) :: bs, r)
  | _ => ([(c, t)], e)

/-- `if`/`elif`/`else`. Layout only: consecutive branches with the same body
are one, their conditions joined by `or` (ruff SIM114; evaluating them in
turn is the same); `if c: return True else: return False` is `return c`
(ruff SIM103). -/
partial def pIf (canon : Bool) (c : PExpr) (negC : PyE) (t e : List PStmt) (ind : Nat) : String :=
  let pad := padOf ind
  if t.isEmpty && e.isEmpty then s!"{pad}if {eT canon ind c}:\n{padOf (ind + 1)}pass\n" else
  if t.isEmpty then s!"{pad}if {(fill canon ind [c] negC).1}:\n{pBlock canon e (ind + 1)}" else
  if retBool t true && retBool e false then s!"{pad}return {eT canon ind c}\n" else
  if retBool t false && retBool e true then s!"{pad}return {(fill canon ind [c] negC).1}\n" else
  let (branches, rest) := chainOf c t e
  -- groups of consecutive branches with the same body (as printed)
  let groups : List (List PExpr × List PStmt) := branches.foldl (init := []) fun gs (c, b) =>
    match gs.getLast? with
    | some (cs, b') =>
      if pBlock false b' (ind + 1) == pBlock false b (ind + 1) then gs.dropLast ++ [(cs ++ [c], b')]
      else gs ++ [([c], b)]
    | none => [([c], b)]
  let heads := groups.mapIdx fun i (cs, b) =>
    let kw := if i == 0 then "if" else "elif"
    let cond := match cs with
      | [c] => eT canon ind c
      | cs => " or ".intercalate (cs.map (eT canon ind · 4))
    s!"{pad}{kw} {cond}:\n{pBlock canon b (ind + 1)}"
  String.join heads ++ (if rest.isEmpty then "" else s!"{pad}else:\n{pBlock canon rest (ind + 1)}")

partial def pStmt (canon : Bool) (s : PStmt) (ind : Nat) : String :=
  let pad := padOf ind
  match s with
  | .let_ _ id _ _ _ (.lam _ _ body (.def_ name sig)) =>
    if name == id then s!"{pad}{sig}\n{pBlock canon body (ind + 1)}"
    else s!"{pad}{sig}\n{pBlock canon body (ind + 1)}{pad}{id} = {name}\n"
  | .let_ _ id _ _ annot e =>
    let a := match annot with | some t => s!": {t}" | none => ""
    s!"{hoisted canon ind e}{pad}{id}{a} = {eT canon ind e 1}\n"
  | .declare _ id _ annot => s!"{pad}{id}: {annot}\n"
  | .assign [t] => s!"{hoisted canon ind t.e}{pad}{t.id} = {eT canon ind t.e 1}\n"
  | .assign ts =>
    s!"{String.join (ts.map (hoisted canon ind ·.e))}{pad}{", ".intercalate (ts.map (·.id))} = {", ".intercalate (ts.map fun t => eT canon ind t.e 1)}\n"
  | .continue_ => s!"{pad}continue\n"
  | .ret e => s!"{hoisted canon ind e}{pad}return {eT canon ind e 0}\n"
  | .unreachable sp => s!"{pad}{(fill canon ind [] sp).1}\n"
  | .loop b => s!"{pad}while True:\n{pBlock canon b (ind + 1)}"
  | .if_ c t e n => hoisted canon ind c ++ pIf canon c n t e ind
  | .match_ sc _ arms dflt form unreach =>
    match form with
    | .twoWay cond negCond a b =>
      let ta := armText canon sc arms dflt unreach a (ind + 1)
      let tb := armText canon sc arms dflt unreach b (ind + 1)
      let cA := (fill canon ind [sc] cond).1
      let cB := (fill canon ind [sc] negCond).1
      let inner := padOf (ind + 1)
      -- (the layout is decided on the printed text, the same in both forms)
      let pa := armText false sc arms dflt unreach a (ind + 1)
      let pb := armText false sc arms dflt unreach b (ind + 1)
      -- an empty arm: one `if` on the other's condition; `return cond` for
      -- arms returning `True` and `False` (ruff SIM103)
      if pa == s!"{inner}pass\n" then s!"{pad}if {cB}:\n{tb}"
      else if pb == s!"{inner}pass\n" then s!"{pad}if {cA}:\n{ta}"
      else if pa == s!"{inner}return True\n" && pb == s!"{inner}return False\n" then s!"{pad}return {cA}\n"
      else if pa == s!"{inner}return False\n" && pb == s!"{inner}return True\n" then s!"{pad}return {cB}\n"
      else s!"{pad}if {cA}:\n{ta}{pad}else:\n{tb}"
    | .block => pBlock canon (dflt.getD [.unreachable unreach]) ind
    | .stmt invalid =>
      let cases := String.join (arms.map fun
        | .mk _ _ pre c b => s!"{pad}    case {c}:\n{pArm canon sc pre b (ind + 2)}")
      let rest := match dflt, invalid with
        | some b, _ => s!"{pad}    case _:\n{pBlock canon b (ind + 2)}"
        | none, some p => s!"{pad}    case _:\n{padOf (ind + 2)}{(fill canon ind [sc] p).1}\n"
        | none, none => ""
      s!"{hoisted canon ind sc}{pad}match {eT canon ind sc 0}:\n{cases}{rest}"
end

/-- The body of a function, at indentation `ind`. -/
def bodyText (b : List PStmt) (ind : Nat := 1) : String := pBlock false b ind

/-- The canonical form of a body (tests/py-ast), at indentation `ind`. -/
def canonBody (b : List PStmt) (ind : Nat := 1) : String := pBlock true b ind

end Ast

end Leanto.Backend.Python
