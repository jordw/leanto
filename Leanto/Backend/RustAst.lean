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

/-- A piece of a template: text, or argument `i` printed at least at `min`. -/
inductive Piece where
  | s (txt : String)
  | a (i min : Nat)
  /-- A group of pieces that is one operand: a condition (`if b == 0 { .. }`) or a cast
  (`x as u64`); the canonical form parenthesises it as `syn` does. -/
  | grp (ps : List Piece)
  /-- Pieces in parentheses that `syn`'s canonical form drops (`(a.rem_euclid(8)) as u32`). -/
  | par (ps : List Piece)
  deriving Inhabited, BEq, Repr

/-- How a primitive is written. Every form prints all of its arguments, in
order. The numbers are leanto's precedence levels (`Rust.paren`): a call or
a path is 19, a unary operator 17, `*` 15, `+` 14, comparisons 9. -/
inductive Form where
  /-- `a sym b`: its own precedence, and the least precedence each operand
  may have without parentheses; `swap`: the operands are written in the
  other order (`i >= xs.len()` for `list_done xs i`). -/
  | infix (sym : String) (own lmin rmin : Nat) (swap : Bool := false)
  /-- The one argument, with nothing around it: a literal `Int::from(5)` is
  written `5` where an operator takes it (Rust types the literal). -/
  | id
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
  /-- Pieces of text and arguments (by position, with the least precedence
  each may have unparenthesized), for the few primitives whose spelling reorders
  or repeats its arguments (`i >= xs.len()` for `list_done xs i`). -/
  | tmpl (pieces : List Piece) (own : Nat)
  /-- `(a, b)`; on one line when it fits in 100 columns, else one element per line. -/
  | tuple
  /-- `a sym b` for the one argument, a comparison `a == b`: the IR's `bool_not` of it, written
  with the operator `sym` (`!=`) in place of the comparison's own. -/
  | negOf (sym : String)
  /-- A comparison of a `uN` (or `char`) as a number against a literal, compared as `u64`s:
  `u64::from(x) o 5`, or `x o 5` when `wide` (already a `u64`); `swapped`: the literal is first.
  The arguments are the IR's `[uN_to_nat x, lit]` (or reversed); the literal's own text is `lit`. -/
  | cmpU (o : String) (swapped wide : Bool) (lit : String)
  deriving Inhabited, BEq, Repr

/-- How a closure is written. -/
inductive LamHead where
  /-- `|a, b| body`: a closure the runtime calls in place; the parameter names as written. -/
  | bar (ids : List String)
  /-- Only its text: a function named instead of a closure that calls it (`fun x => g x` is `g`). -/
  | name (txt : String)
  /-- `Arc::new(move |a: T, b: U| body)`, or `Arc::new(callee)`, `as cast`, after the `lets` that
  clone what it captures (`{ let x = x.clone(); … }`, or `let x = *x;` for a `Copy` one): a function value. -/
  | arc (lets : List (String × Bool)) (callee : Option String) (params : List String) (cast : Option String)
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
  /-- `(*e)`, a boxed field read through its `Box` (`Rec`): the value itself. -/
  | parenDeref (e : RExpr)
  /-- `head(e)`: `Rec::new(e)` boxes a field's value, `Rec::unwrap_or_clone(x.f)` moves it out of
  its box (a clone when shared); both denote the value. -/
  | recCall (head : String) (e : RExpr)
  /-- A call of a user function, written `id(args)`. -/
  | call (f : Name) (id : String) (args : List RExpr)
  /-- A runtime function, method or operator that implements `op`. -/
  | prim (op : IR.Prim) (form : Form) (args : List RExpr)
  /-- A field read: `e.txt`; `f` is the IR field. -/
  | field (e : RExpr) (f : String) (txt : String)
  /-- A structure value or a constructor: `head { a: x, b, … }` (`head` alone with no
  fields, and `head {}` for a structure without any when `braces`); a field whose
  value is the local of its own name is written bare (`short`). -/
  | construct (ty : Name) (ctor : String) (head : String) (braces : Bool) (fs : List RField)
  /-- A function value (`Val.fn`): a closure of the IR parameters `ps` (name, type) and result `ret`
  whose body is the tree `body`; `head` is how it is written. -/
  | lam (ps : List (String × Ty)) (ret : Ty) (body : List RStmt) (head : LamHead)
  /-- A call of a function value: `f(args)`, `(f)(args)` when `paren`. -/
  | apply (f : RExpr) (paren : Bool) (args : List RExpr)
  deriving Inhabited
/-- One field of a `construct`: the IR field `f`, its Rust name `txt`. A field whose `txt` starts with `..` is not written: the literal's
`..base` supplies it, `base` being the rest of `txt`. -/
inductive RField where
  | mk (f txt : String) (short : Bool) (e : RExpr)

/-- A tuple of names and the expressions they are assigned: `(a, b) = (e, g)`. -/
inductive RAssign where
  | mk (x id : String) (e : RExpr)

inductive RStmt where
  /-- `let [mut] id[: T] = e;` -/
  | let_ (x id : String) (ty : Ty) (mut_ : Bool) (annot : String) (e : RExpr)
  /-- `let [mut] id: T;`; `tyTxt` is empty when the join point it declares is initialised by the
  `let` of the `if`/`match` that assigns it (`join`), and nothing is written. -/
  | declare (x id : String) (ty : Ty) (mut_ : Bool) (tyTxt : String)
  /-- `id = e;`, or `(a, b) = (e, g);` -/
  | assign (ts : List RAssign)
  /-- The same assignment as the last statement of a branch that initialises a `let`: written as the
  value `e`, or `(e, g)`. -/
  | assignVal (ts : List RAssign)
  /-- The same assignment initialising its own join point: `let pat = e;` (the declaration it
  assigns is folded into it). -/
  | assignJoin (pat : String) (ts : List RAssign)
  /-- `id += k;`, the index step: `id = id + k` -/
  | addAssign (x id : String) (k : RExpr)
  /-- `if c { t } else { e }`; `join`: `let pat = if c { … } else { … };`, the branches end in
  `assignVal` of the targets `pat` binds. -/
  | if_ (join : Option String) (c : RExpr) (t e : List RStmt)
  | loop (body : List RStmt)
  | continue_
  /-- `return e;`, or `e` when `tail`. -/
  | ret (tail : Bool) (e : RExpr)
  /-- `unreachable!()` -/
  | unreachable (tail : Bool)
  /-- `match scrut { pat => body, … }`, as a `let pat = …;` when `join`. `dflt` is the `_ => …` arm. -/
  | match_ (join : Option String) (scrut : RExpr) (ty : Ty) (arms : List RArm) (dflt : Option (List RStmt))

/-- One arm: the IR arm for constructor `ctor` binding `binds` (field, local), and the
pattern text `pat` (it lists only the bindings the body uses). `pre`: the lines written first in the
arm, `let l = Rec::unwrap_or_clone(l);` for a boxed field it binds (the value itself again). -/
inductive RArm where
  | mk (ctor : String) (binds : List (String × String)) (pat : String) (pre : List String) (body : List RStmt)
end

def RAssign.x : RAssign → String | .mk x _ _ => x
def RAssign.id : RAssign → String | .mk _ id _ => id
def RAssign.e : RAssign → RExpr | .mk _ _ e => e

structure RFn where
  name : Name
  params : List (String × Ty)
  ret : Ty
  body : List RStmt

/-! ## The printer -/

def padOf (ind : Nat) : String := String.join (List.replicate ind "    ")

def paren (p min : Nat) (s : String) : String := if p < min then s!"({s})" else s

/-- A block that ends `let x = e; x` is written as ending in `e`: the printer fuses the two statements
(the IR keeps both). -/
def fuseRet (b : List RStmt) : List RStmt :=
  match b.reverse with
  | .ret true (.var _ x) :: .let_ _ y _ false _ e :: rest =>
    if x == y then (RStmt.ret true e :: rest).reverse else b
  | .assignVal [.mk t id (.var _ x)] :: .let_ _ y _ false _ e :: rest =>
    if x == y then (RStmt.assignVal [.mk t id e] :: rest).reverse else b
  | _ => b

/-- `let v = s.last().unwrap(); s = s.pop();` (the IR's `stack_top` then `stack_pop` of one local) is
written `let v = s.take_last();`, which moves the value out instead of cloning it: the printer
writes the two statements of the tree as one line. -/
def takeLet? : RStmt → List RStmt → Option (String × Bool × String × List RStmt)
  | .let_ _ id _ m _ (.prim .stack_top _ [.var _ s]), .assign [.mk _ s' (.prim .stack_pop _ [.var _ s''])] :: rest =>
    if s == s' && s == s'' then some (id, m, s, rest) else none
  | _, _ => none

/-- The arms of an option or except match in the order the printer writes them: `None`/`Ok` first. -/
def armOrder (ty : Ty) (arms : List RArm) : List RArm :=
  match ty with
  | .option _ => (arms.filter fun | .mk c .. => c == "none") ++ (arms.filter fun | .mk c .. => c != "none")
  | .except .. => (arms.filter fun | .mk c .. => c == "ok") ++ (arms.filter fun | .mk c .. => c != "ok")
  | _ => arms

mutual
/-- The text of an expression at indentation `ind` (the column of the statement it
is in) and its precedence level. -/
partial def pE (ind : Nat) : RExpr → String × Nat
  | .var _ id => (id, 19)
  | .lit _ txt p => (txt, p)
  | .clone e => let (s, p) := pE ind e; (s!"{paren p 19 s}.clone()", 19)
  | .borrow e => let (s, p) := pE ind e; (s!"&{paren p 17 s}", 17)
  | .deref e => let (s, p) := pE ind e; (s!"*{paren p 17 s}", 17)
  | .parenDeref e => let (s, p) := pE ind e; (s!"(*{paren p 17 s})", 19)
  | .recCall head e => (s!"{head}({(pE ind e).1})", 19)
  | .call _ id as => (s!"{id}({", ".intercalate (pEs ind as)})", 19)
  | .prim _ form as =>
    match form, as with
    | .infix sym own lmin rmin false, [a, b] =>
      let (sa, pa) := pE ind a
      let (sb, pb) := pE ind b
      (s!"{paren pa lmin sa} {sym} {paren pb rmin sb}", own)
    | .infix sym own lmin rmin true, [a, b] =>
      let (sa, pa) := pE ind a
      let (sb, pb) := pE ind b
      (s!"{paren pb lmin sb} {sym} {paren pa rmin sa}", own)
    | .id, [a] => pE ind a
    | .method name, r :: rest =>
      let (s, p) := pE ind r
      (s!"{paren p 19 s}.{name}({", ".intercalate (pEs ind rest)})", 19)
    | .func path, as => (s!"{path}({", ".intercalate (pEs ind as)})", 19)
    | .cast ty, [a] => (s!"{(pE ind a).1} as {ty}", 19)
    | .prefix sym, [a] =>
      let (s, p) := pE ind a
      let s := paren p 17 s
      (s!"{sym}{if s.startsWith sym then s!"({s})" else s}", 17)
    | .postfix sfx, [a] => let (s, p) := pE ind a; (s!"{paren p 19 s}{sfx}", 19)
    | .index, [a, i] => let (s, p) := pE ind a; (s!"{paren p 19 s}[{(pE ind i).1}]", 19)
    | .tmpl ps own, as => (pPieces ind as.toArray ps, own)
    | .negOf sym, [.prim _ (.infix _ own lmin rmin false) [a, b]] =>
      let (sa, pa) := pE ind a
      let (sb, pb) := pE ind b
      (s!"{paren pa lmin sa} {sym} {paren pb rmin sb}", own)
    | .cmpU o sw wide lit, [a, b] =>
      let side := match (if sw then b else a) with
        | .prim _ _ [x] =>
          let (sx, px) := pE ind x
          if wide then paren px 10 sx else s!"u64::from({sx})"
        | _ => "?"
      (if sw then s!"{lit} {o} {side}" else s!"{side} {o} {lit}", 9)
    | .tuple, [a, b] =>
      let (sa, sb) := ((pE (ind + 1) a).1, (pE (ind + 1) b).1)
      let one := s!"({sa}, {sb})"
      if (padOf ind).length + one.length <= 100 then (one, 20)
      else
        let pad1 := padOf (ind + 1)
        (s!"(\n{pad1}{sa},\n{pad1}{sb},\n{padOf ind})", 20)
    | _, _ => ("?", 19)
  | .field e _ txt => let (s, p) := pE ind e; (s!"{paren p 19 s}.{txt}", 19)
  | .apply f par as =>
    let (s, p) := pE ind f
    (s!"{if par then s!"({s})" else paren p 19 s}({", ".intercalate (pEs ind as)})", 19)
  | .lam _ _ body head =>
    let bodyTxt := match body with
      | [.ret _ e] => (pE ind e).1
      | _ => s!"\{\n{pBlock body (ind + 1)}{padOf ind}}"
    match head with
    | .name txt => (txt, 19)
    | .bar ids => (s!"|{", ".intercalate ids}| {bodyTxt}", 1)
    | .arc lets callee params cast =>
      let core := match callee with
        | some g => s!"Arc::new({g})"
        | none => s!"Arc::new(move |{", ".intercalate params}| {bodyTxt})"
      let (core, p) := match cast with
        | some ty => (s!"{core} as {ty}", 16)
        | none => (core, 19)
      if lets.isEmpty then (core, p)
      else
        let ls := lets.map fun (id, copy) => if copy then s!"let {id} = *{id};" else s!"let {id} = {id}.clone();"
        (s!"\{ {" ".intercalate ls} {core} }", 20)
  | .construct _ _ head braces fs =>
    if fs.isEmpty then (if braces then s!"{head} \{}" else head, 20)
    else
      let omitted := fs.filter fun | .mk _ txt _ _ => txt.startsWith ".."
      let fs := fs.filter fun | .mk _ txt _ _ => !txt.startsWith ".."
      let base := match omitted with | .mk _ txt _ _ :: _ => [txt] | [] => []
      let parts := (fs.map fun
        | .mk _ txt short e =>
          let s := (pE (ind + 1) e).1
          if short then s else s!"{txt}: {s}") ++ base
      if fs.isEmpty && !base.isEmpty then ((base.head!.drop 2).toString, 19) else
      let one := s!"{head} \{ {", ".intercalate parts} }"
      if (padOf ind).length + one.length <= 100 || parts.length < 2 then (one, 20)
      else
        let pad1 := padOf (ind + 1)
        let lines := (parts.take (parts.length - base.length)).map (s!"{pad1}{·},\n") ++ base.map (s!"{pad1}{·}\n")
        (s!"{head} \{\n{String.join lines}{padOf ind}}", 20)

partial def pPieces (ind : Nat) (as : Array RExpr) (ps : List Piece) : String :=
  String.join (ps.map fun
    | .s t => t
    | .a i m => match as[i]? with
      | some a => let (s, p) := pE ind a; paren p m s
      | none => "?"
    | .grp qs => pPieces ind as qs
    | .par qs => s!"({pPieces ind as qs})")

partial def exprText (ind : Nat) (e : RExpr) : String := (pE ind e).1

partial def pEs (ind : Nat) : List RExpr → List String
  | [] => []
  | e :: es => (pE ind e).1 :: pEs ind es

/-- A branch of an `if`: `{ s }` when it is one tail value that fits on a
line, else the lines of its statements, one level in. -/
partial def pBlockBody (b : List RStmt) (ind : Nat) : String :=
  match b with
  | [.ret true e] =>
    let s := exprText ind e
    if !s.contains '\n' && s.length ≤ 60 then s!"\{ {s} }"
    else s!"\{\n{pBlock b (ind + 1)}{padOf ind}}"
  | [.assignVal ts] =>
    let s := valueText ind ts
    if !s.contains '\n' && s.length ≤ 60 then s!"\{ {s} }"
    else s!"\{\n{pBlock b (ind + 1)}{padOf ind}}"
  | _ => s!"\{\n{pBlock b (ind + 1)}{padOf ind}}"

/-- The value of an assignment as a branch's last statement: the one value, or the tuple. -/
partial def valueText (ind : Nat) (ts : List RAssign) : String :=
  match ts with
  | [t] => exprText ind t.e
  | _ => s!"({", ".intercalate (ts.map (exprText ind ·.e))})"

/-- A match on a list, written `if xs.is_empty() { nil } else { pre; cons }`: the arms by constructor. -/
partial def pListIf (sc : RExpr) (arms : List RArm) (ind : Nat) (n1 n2 sfx : String := "") : String :=
  let (n1, n2, sfx) := if n1.isEmpty then ("nil", "cons", ".is_empty()") else (n1, n2, sfx)
  let (s, p) := pE ind sc
  let nilB := match arms.find? (fun | .mk c .. => c == n1) with | some (.mk _ _ _ _ b) => b | none => []
  let (pre, consB) := match arms.find? (fun | .mk c .. => c == n2) with
    | some (.mk _ _ _ pre b) => (pre, b) | none => ([], [])
  let tb := pBlockBody nilB ind
  let eb := if let [l] := pre then
      (if l.startsWith "\x01" then s!"\{ {l.drop 1} }" else
        s!"\{\n{padOf (ind + 1)}{l}\n{pBlock consB (ind + 1)}{padOf ind}}")
    else if pre.isEmpty then
      (match consB with
        | [.if_ none c2 t2 e2] => pIf c2 t2 e2 ind
        | _ => pBlockBody consB ind)
    else s!"\{\n{String.join (pre.map fun l => s!"{padOf (ind + 1)}{l}\n")}{pBlock consB (ind + 1)}{padOf ind}}"
  s!"if {paren p 19 s}{sfx} {tb} else {eb}"

/-- An `if` as text starting at the current column. -/
partial def pIf (c : RExpr) (t e : List RStmt) (ind : Nat) : String :=
  let tb := pBlockBody t ind
  if e.isEmpty then s!"if {exprText ind c} {tb}"
  else match e with
    | [.if_ _ c2 t2 e2] => s!"if {exprText ind c} {tb} else {pIf c2 t2 e2 ind}"
    | _ => s!"if {exprText ind c} {tb} else {pBlockBody e ind}"

partial def pStmt (s : RStmt) (ind : Nat) : String :=
  let pad := padOf ind
  match s with
  | .let_ _ id _ m annot e => s!"{pad}let {if m then "mut " else ""}{id}{annot} = {exprText ind e};\n"
  | .declare _ id _ m tyTxt => if tyTxt.isEmpty then "" else s!"{pad}let {if m then "mut " else ""}{id}: {tyTxt};\n"
  | .assignVal ts => s!"{pad}{valueText ind ts}\n"
  | .assignJoin pat ts => s!"{pad}let {pat} = {valueText ind ts};\n"
  | .assign [t] => s!"{pad}{t.id} = {exprText ind t.e};\n"
  | .assign ts =>
    s!"{pad}({", ".intercalate (ts.map (·.id))}) = ({", ".intercalate (ts.map (exprText ind ·.e))});\n"
  | .addAssign _ id k => s!"{pad}{id} += {exprText ind k};\n"
  | .if_ none c t e => s!"{pad}{pIf c t e ind}\n"
  | .if_ (some pat) c t e => s!"{pad}let {pat} = {pIf c t e ind};\n"
  | .loop b => s!"{pad}loop \{\n{pBlock b (ind + 1)}{pad}}\n"
  | .continue_ => s!"{pad}continue;\n"
  | .ret true e => s!"{pad}{exprText ind e}\n"
  | .ret false e => s!"{pad}return {exprText ind e};\n"
  | .unreachable true => s!"{pad}unreachable!()\n"
  | .unreachable false => s!"{pad}unreachable!();\n"
  | .match_ join sc (.list _) arms _ =>
    match join with
    | none => s!"{pad}{pListIf sc arms ind}\n"
    | some pat => s!"{pad}let {pat} = {pListIf sc arms ind};\n"
  | .match_ join sc ty arms0 d =>
    let arms := armOrder ty arms0
    if (match ty with | .option _ => d.isNone && !arms.any (fun | .mk c _ pat _ _ => c == "some" && !pat.isEmpty) | _ => false) then
      let t := pListIf sc arms ind "none" "some" ".is_none()"
      match join with
      | none => s!"{pad}{t}\n"
      | some pat => s!"{pad}let {pat} = {t};\n"
    else
    let one := fun (pat : String) (pre : List String) (b : List RStmt) =>
      let pad1 := padOf (ind + 1)
      if !pre.isEmpty then none else
      match b with
      | [.ret true e] =>
        let s := exprText ind e
        if !s.contains '\n' then some s!"{pad1}{pat} => {s},\n" else none
      | [.ret false e] => some s!"{pad1}{pat} => return {exprText ind e},\n"
      | [.assignVal ts] =>
        let s := valueText ind ts
        if !s.contains '\n' then some s!"{pad1}{pat} => {s},\n" else none
      | _ => none
    let arm := fun (pat : String) (pre : List String) (b : List RStmt) =>
      match one pat pre b with
      | some t => t
      | none =>
        let lines := String.join (pre.map fun l => s!"{padOf (ind + 2)}{l}\n")
        s!"{padOf (ind + 1)}{pat} => \{\n{lines}{pBlock b (ind + 2)}{padOf (ind + 1)}}\n"
    let m := s!"match {exprText ind sc} \{\n{String.join (pArms arms ind arm)}{match d with | some b => arm "_" [] b | none => ""}{pad}}"
    match join with
    | none => s!"{pad}{m}\n"
    | some pat => s!"{pad}let {pat} = {m};\n"

partial def pArms (arms : List RArm) (ind : Nat) (arm : String → List String → List RStmt → String) : List String :=
  match arms with
  | [] => []
  | .mk _ _ pat pre b :: rest => arm pat pre b :: pArms rest ind arm

partial def pBlock (b : List RStmt) (ind : Nat) : String :=
  match fuseRet b with
  | s :: rest =>
    match takeLet? s rest with
    | some (id, m, sid, rest') => s!"{padOf ind}let {if m then "mut " else ""}{id} = {sid}.take_last();\n{pBlock rest' ind}"
    | none => pStmt s ind ++ pBlock rest ind
  | [] => ""
end

/-! ## The canonical form

`canonE`/`canonB` write a tree as one line of Rust with every compound
expression (an operator, a cast, a `&`, a `*`) in parentheses and no
whitespace, by the tree's own structure and not by the printer's rules. The
check in `tests/rs-ast` parses the printed file with `syn`, writes each
function's body in the same form from the syntax tree, and compares: so a
precedence the printer got wrong, a parenthesis it dropped or an operand it
swapped makes the two differ. -/

def noWs (s : String) : String := String.ofList (s.toList.filter fun c => !c.isWhitespace)

mutual
partial def canonE : RExpr → String
  | .var _ id => id
  | .lit _ txt _ => noWs txt
  | .clone e => s!"{canonE e}.clone()"
  | .borrow e => s!"(&{canonE e})"
  | .deref e => s!"(*{canonE e})"
  | .parenDeref e => s!"(*{canonE e})"
  | .recCall head e => s!"{noWs head}({canonE e})"
  | .call _ id as => s!"{noWs id}({",".intercalate (canonEs as)})"
  | .prim _ form as =>
    match form, as with
    | .infix sym _ _ _ false, [a, b] => s!"({canonE a}{sym}{canonE b})"
    | .infix sym _ _ _ true, [a, b] => s!"({canonE b}{sym}{canonE a})"
    | .id, [a] => canonE a
    | .method name, r :: rest => s!"{canonE r}.{name}({",".intercalate (canonEs rest)})"
    | .func path, as => s!"{noWs path}({",".intercalate (canonEs as)})"
    | .cast ty, [a] => s!"({canonE a}as{noWs ty})"
    | .prefix sym, [a] => s!"({sym}{canonE a})"
    | .postfix sfx, [a] => s!"{canonE a}{sfx}"
    | .index, [a, i] => s!"{canonE a}[{canonE i}]"
    | .tuple, [a, b] => s!"({canonE a},{canonE b})"
    | .negOf sym, [.prim _ (.infix _ _ _ _ false) [a, b]] => s!"({canonE a}{sym}{canonE b})"
    | .cmpU o sw wide lit, [a, b] =>
      let side := match (if sw then b else a) with
        | .prim _ _ [x] => if wide then canonE x else s!"u64::from({canonE x})"
        | _ => "?"
      if sw then s!"({lit}{o}{side})" else s!"({side}{o}{lit})"
    | .tmpl ps own, as =>
      let txt := canonPieces as.toArray ps
      if own < 19 then s!"({txt})" else txt
    | _, _ => "?"
  | .field e _ txt => s!"{canonE e}.{txt}"
  | .apply f _ as => s!"{canonE f}({",".intercalate (canonEs as)})"
  | .lam _ _ body head =>
    let bodyC := match body with
      | [.ret _ e] => canonE e
      | _ => s!"\{{canonB body}}"
    match head with
    | .name txt => noWs txt
    | .bar ids => s!"|{",".intercalate (ids.map noWs)}|{bodyC}"
    | .arc lets callee params cast =>
      let core := match callee with
        | some g => s!"Arc::new({noWs g})"
        | none => s!"Arc::new(move|{",".intercalate (params.map noWs)}|{bodyC})"
      let core := match cast with
        | some ty => s!"({core}as{noWs ty})"
        | none => core
      if lets.isEmpty then core
      else s!"\{{String.join (lets.map fun (id, copy) => if copy then s!"let{id}=(*{id});" else s!"let{id}={id}.clone();")}{core}}"
  | .construct _ _ head braces fs =>
    if fs.isEmpty then (if braces then s!"{noWs head}\{}" else noWs head)
    else
      let omitted := fs.filter fun | .mk _ txt _ _ => txt.startsWith ".."
      let fs := fs.filter fun | .mk _ txt _ _ => !txt.startsWith ".."
      let base := match omitted with | .mk _ txt _ _ :: _ => [noWs txt] | [] => []
      if fs.isEmpty && !base.isEmpty then ((base.head!.drop 2).toString) else
      s!"{noWs head}\{{",".intercalate ((fs.map fun
        | .mk _ txt short e => if short then canonE e else s!"{txt}:{canonE e}") ++ base)}}"

partial def canonPieces (as : Array RExpr) (ps : List Piece) : String :=
  String.join (ps.map fun
    | .s t => noWs t
    | .a i _ => match as[i]? with | some a => canonE a | none => "?"
    | .grp qs => s!"({canonPieces as qs})"
    | .par qs => canonPieces as qs)

partial def canonEs : List RExpr → List String
  | [] => []
  | e :: es => canonE e :: canonEs es

partial def canonS : RStmt → String
  | .let_ _ id _ m annot e => s!"let{if m then "mut" else ""}{id}{noWs annot}={canonE e};"
  | .declare _ id _ m tyTxt => if tyTxt.isEmpty then "" else s!"let{if m then "mut" else ""}{id}:{noWs tyTxt};"
  | .assignJoin pat ts => s!"let{noWs pat}={canonS (.assignVal ts)};"
  | .assignVal [t] => canonE t.e
  | .assignVal ts => s!"({",".intercalate (ts.map (canonE ·.e))})"
  | .assign [t] => s!"{t.id}={canonE t.e};"
  | .assign ts => s!"({",".intercalate (ts.map (·.id))})=({",".intercalate (ts.map (canonE ·.e))});"
  | .addAssign _ id k => s!"{id}+={canonE k};"
  | .if_ none c t e => s!"{canonIf c t e}"
  | .if_ (some pat) c t e => s!"let{noWs pat}={canonIf c t e};"
  | .loop b => s!"loop\{{canonB b}}"
  | .continue_ => "continue;"
  | .ret true e => canonE e
  | .ret false e => s!"return{canonE e};"
  | .unreachable true => "unreachable!()"
  | .unreachable false => "unreachable!();"
  | .match_ join sc (.list _) arms _ => canonListIf join sc arms "nil" "cons" ".is_empty()"
  | .match_ join sc ty arms0 d =>
    let arms := armOrder ty arms0
    if (match ty with | .option _ => d.isNone && !arms.any (fun | .mk c _ pat _ _ => c == "some" && !pat.isEmpty) | _ => false)
    then canonListIf join sc arms "none" "some" ".is_none()"
    else canonMatch join sc arms d

partial def canonListIf (join : Option String) (sc : RExpr) (arms : List RArm) (n1 n2 sfx : String) : String :=
    let nilB := match arms.find? (fun | .mk c .. => c == n1) with | some (.mk _ _ _ _ b) => b | none => []
    let (pre, consB) := match arms.find? (fun | .mk c .. => c == n2) with
      | some (.mk _ _ _ pre b) => (pre, b) | none => ([], [])
    let eb := if let [l] := pre then
        (if l.startsWith "\x01" then s!"\{{noWs (l.drop 1).toString}}" else s!"\{{noWs l}{canonB consB}}")
      else if pre.isEmpty then
        (match consB with
          | [.if_ none c2 t2 e2] => canonIf c2 t2 e2
          | _ => s!"\{{canonB consB}}")
      else s!"\{{String.join (pre.map noWs)}{canonB consB}}"
    let m := s!"if{canonE sc}{sfx}\{{canonB nilB}}else{eb}"
    match join with
    | none => m
    | some pat => s!"let{noWs pat}={m};"

partial def canonMatch (join : Option String) (sc : RExpr) (arms : List RArm) (d : Option (List RStmt)) : String :=
    let m := s!"match{canonE sc}\{{String.join (canonArms arms)}{match d with | some b => s!"_=>\{{canonB b}}" | none => ""}}"
    match join with
    | none => m
    | some pat => s!"let{noWs pat}={m};"

partial def canonArms : List RArm → List String
  | [] => []
  | .mk _ _ pat pre b :: rest => s!"{noWs pat}=>\{{String.join (pre.map noWs)}{canonB b}}" :: canonArms rest

partial def canonIf (c : RExpr) (t e : List RStmt) : String :=
  if e.isEmpty then s!"if{canonE c}\{{canonB t}}"
  else match e with
    | [.if_ _ c2 t2 e2] => s!"if{canonE c}\{{canonB t}}else{canonIf c2 t2 e2}"
    | _ => s!"if{canonE c}\{{canonB t}}else\{{canonB e}}"

partial def canonB (b : List RStmt) : String :=
  match fuseRet b with
  | s :: rest =>
    match takeLet? s rest with
    | some (id, m, sid, rest') => s!"let{if m then "mut" else ""}{id}={sid}.take_last();{canonB rest'}"
    | none => canonS s ++ canonB rest
  | [] => ""
end

end Leanto.Backend.Rust.Ast
