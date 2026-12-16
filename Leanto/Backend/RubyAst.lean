import Leanto.IR

/-!
# A Lean AST for the Ruby leanto emits in function bodies, and its printer

`Leanto/Backend/Ruby.lean` builds this tree from the Core IR (`bBlock`, the
only path a function body takes to text), `Correctness/Target/Ruby/` gives it a
value semantics and proves a checker (`Leanto.Backend.Ruby.Ast.chkFn`,
Leanto/Backend/RubyCheck.lean) sound against the IR evaluator, and the printer
below turns it into text. The printer is deliberately dumb: it adds
parentheses by operator precedence, indentation and line breaks, and never
looks at a type or at what a primitive means.

**Shape.** The tree is IR-shaped, as Java's is (Leanto/Backend/JavaAst.lean):
one `RStmt` for each IR statement, one `RExpr` for each IR expression. What an
operation *means* is carried by the IR primitive it implements (`op`), what it
*looks like* by its `Form`: the spelling is the trust boundary between the Lean
primitive and the Ruby operator, core method or runtime function that
implements it (`runtime/rb/lib/leanto/runtime.rb`, Correctness/Runtime/Ruby*.lean),
and the check that the text is the tree's is `tests/rb-ast` (the text parsed
back with Ruby's own parser, Prism, and compared with the tree's fully
parenthesised form, `canonText`).

**Ruby's spelling of control flow** is in the tree, so that the checks in
RubyCheck.lean can see it: a `return` written as the value of the method or
lambda (`ret true e`, an implicit return), a loop written `loop do … end`
(whose block gives each iteration fresh locals) or `while true`, a function
value passed as a block (`Piece.fn`), and how a `match` is written.

**Names.** A local is `var x id`: `x` is the IR local, `id` how it is written
(Ruby keywords escaped, locals made unique). A call is `call f txt`: `f` is the
IR function, `txt` how it is written (`::M::LeanImpl.f`).
-/

namespace Leanto.Backend.Ruby.Ast

open Leanto.IR
open Lean (Name)

/-- A piece of a template: text, or an argument printed at least at a precedence. -/
inductive Piece where
  | s (txt : String)
  /-- argument `i`, parenthesised when its precedence is below `min` -/
  | a (i min : Nat)
  /-- `-` and argument `i` at `min`, parenthesised also when its text starts with `-`
  (`-(-a)`, never `--a`) -/
  | neg (i min : Nat)
  /-- argument `j` of argument `i` (a primitive node): the spelling of two nested
  primitives as one (`a != b` for `bool_not (nat_eq a b)`) -/
  | aa (i j min : Nat)
  /-- `recv.meth(extra) { |ps| e }` when argument `f` is a lambda whose body is one
  `return e`, else `recv.meth(extra, &f)`: argument `r` the receiver, `extra` the
  arguments before the function, `dot` `.` or `&.` -/
  | fn (r : Nat) (meth : String) (extra : List Nat) (f : Nat) (dot : String)
  /-- `head(extra) { |ps| e }`, or `head(extra, &f)`: a runtime function that takes the
  function argument `f` as its block -/
  | rfn (head : String) (extra : List Nat) (f : Nat)
  deriving Inhabited, BEq, Repr

/-- How a primitive is written. -/
inductive Form where
  /-- Pieces of text and arguments (by position), with the precedence of the whole. -/
  | tmpl (ps : List Piece) (own : Nat)
  /-- Argument `i` alone, at its own precedence. -/
  | pass (i : Nat)
  /-- A chain of `list_cons` as one call: the node's arguments `[h, t]`, then `t`'s while
  it is a `list_cons`, ending in a `list_nil` (`many(a, b, c)`) or another tail
  (`one(a, t)` for one element, `onto(a, b, t)`). -/
  | consLit (one many onto : String)
  /-- `array_to_list` of a chain of `list_cons` ending in `list_nil`: the array literal
  `[a, b, c]`. -/
  | arrOfList
  /-- A chain of `array_push` as one array literal, `[*a, x, y]`. -/
  | pushLit
  deriving Inhabited, BEq, Repr

/-- How a `construct` is written. -/
inductive CHow where
  /-- `:c`, an enum's symbol. -/
  | sym (txt : String)
  /-- `cls.meth(f: e, …)`, or `cls.meth` with no field. -/
  | new (cls meth : String)
  /-- `id.meth(f: e, …)` for the fields not in `copied` (each `x.f` in the tree), or `id`
  alone when every field is omitted: a copy of the local `x` with some fields changed. -/
  | with (x id meth : String) (copied : List String)
  deriving Inhabited, BEq, Repr

mutual
/-- A Ruby expression. -/
inductive RExpr where
  | var (x id : String)
  /-- A literal: `l` is its value, `txt` how it is written, `prec` its level. -/
  | lit (l : Lit) (txt : String) (prec : Nat)
  /-- A call of a user function, written `txt(args)`. -/
  | call (f : Name) (txt : String) (args : List RExpr)
  /-- An operator, core method or runtime function that implements `op`. -/
  | prim (op : IR.Prim) (form : Form) (args : List RExpr)
  /-- A `Data` member: `e.txt`; `f` is the IR field. -/
  | field (e : RExpr) (f : String) (txt : String)
  /-- A structure value or a constructor, written as `how` says. -/
  | construct (ty : Name) (ctor : String) (how : CHow) (fs : List RField)
  /-- A function value: `->(ids) { body }`, of the IR parameters `ps` and result `ret`.
  `conv`: the parameters of a list or array type it converts first, each `id = fn(id)`
  (the IR's apply binds a parameter at its type, `Eval.coerce`). -/
  | lam (ps : List (String × Ty)) (ret : Ty) (ids : List String) (conv : List (String × String))
      (body : List RStmt)
  /-- A call of a function value: `f.(args)`. -/
  | apply (f : RExpr) (args : List RExpr)
  /-- `e` bound at a type whose kind is an array (`arr`) or a list: `fn(e)`, the runtime's
  conversion (the IR's `Eval.coerce`) -/
  | coerce (arr : Bool) (fn : String) (e : RExpr)
  deriving Inhabited

/-- One field of a `construct`: the IR field `f`, written `txt:`. -/
inductive RField where
  | mk (f : String) (txt : String) (e : RExpr)

/-- One target of a (simultaneous) assignment: the IR local `x`, written `id`. -/
inductive RAssign where
  | mk (x id : String) (e : RExpr)

inductive RStmt where
  /-- `id = e` (`mut_`: the IR's `var_`, a local that is reassigned) -/
  | local (x id : String) (ty : Ty) (mut_ : Bool) (e : RExpr)
  /-- A join point's local: nothing is written (Ruby's locals assigned in a branch
  stay visible after it). -/
  | declare (x : String) (ty : Ty)
  /-- `a, b = e, f`: every value first, then the targets (Ruby's multiple assignment). -/
  | assign (ts : List RAssign)
  /-- `if c … else … end` (`unless c` when `t` is empty, `elsif` for an `else` that is
  one `if`). -/
  | if_ (c : RExpr) (t e : List RStmt)
  /-- `loop do … end` (`fresh`: each iteration's locals are its own) or `while true … end`. -/
  | loop (fresh : Bool) (body : List RStmt)
  /-- `next` -/
  | continue_
  /-- `return e`, or `e` alone when `implicit`: the last value of the method or lambda. -/
  | ret (implicit : Bool) (e : RExpr)
  /-- `::Leanto::Rt.unreachable`, `txt` the call. -/
  | unreachable (txt : String)
  /-- A `match`: how it is written is `how`. -/
  | match_ (scrut : RExpr) (ty : Ty) (arms : List RArm) (dflt : Option (List RStmt)) (how : RMatch)

/-- One arm: the IR arm for constructor `ctor` binding `binds` (field, local);
`pat` its `when` pattern, `pre` the lines that bind the fields the body uses,
each `id = x<sfx>` for the scrutinee `x` (`h = xs.head`). -/
inductive RArm where
  | mk (ctor : String) (binds : List (String × String)) (pat : String) (pre : List (String × String))
      (body : List RStmt)

/-- How a `match` is written. -/
inductive RMatch where
  /-- `if x<sfx> … else … end` (a list, an option, an `Except`): the arm for `a`
  first; a missing arm is the default block, or `unreach`. -/
  | twoWay (a b sfx unreach : String)
  /-- `case x when <pat> … else … end`; with no default block the `else` is
  `<bad>(x, <ty>)` (a value of no constructor: one host code built wrongly). -/
  | caseWhen (bad ty : String)
  /-- No arm: the default block alone, or `unreach`. -/
  | dfltOnly (unreach : String)
end

instance : Inhabited RStmt := ⟨.continue_⟩

def RAssign.x : RAssign → String | .mk x _ _ => x
def RAssign.id : RAssign → String | .mk _ id _ => id
def RAssign.e : RAssign → RExpr | .mk _ _ e => e

/-- A translated function: the IR function's name, parameters and result, and its body. -/
structure RFn where
  name : Name
  params : List (String × Ty)
  ret : Ty
  body : List RStmt
  deriving Inhabited

/-! ## The printer

`full`: every operand, argument and value in parentheses (`canonText`); the
text Prism parses back is compared with it, parentheses dropped, by
`tests/rb-ast`. Precedence levels: atom 20, call 19, `**` 18, `!` `~` 17,
unary `-` 16, `* / %` 15, `+ -` 14, `<< >>` 13, `&` 12, `| ^` 11,
`< <= > >=` 10, `== !=` 9, `&&` 8, `||` 7, `?:` 5. -/

def padOf (ind : Nat) : String := String.join (List.replicate ind "  ")

def paren (full : Bool) (p min : Nat) (s : String) : String :=
  if full || p < min then s!"({s})" else s

/-- `[a, b, c]`, broken into lines of about 100 columns when long (in a
statement at indentation `ind`). -/
def seqLit (opn close : String) (items : List String) (ind : Nat) : String := Id.run do
  let one := opn ++ ", ".intercalate items ++ close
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
  return opn ++ "\n" ++ "\n".intercalate (lines.toList.map (pad ++ "  " ++ ·)) ++ "\n" ++ pad ++ close

def arrayLit (items : List String) (ind : Nat) : String := seqLit "[" "]" items ind

/-- The elements of a chain of `list_cons` (any form), and its tail unless it is `[]`. -/
def consItems : RExpr → List RExpr × Option RExpr
  | .prim .list_cons _ [h, t] => let (hs, r) := consItems t; (h :: hs, r)
  | .prim .list_nil _ [] => ([], none)
  | e => ([], some e)

/-- The base of a chain of `array_push` unless it is empty, and the elements pushed. -/
def pushItems : RExpr → Option RExpr × List RExpr
  | .prim .array_push _ [a, x] => let (b, xs) := pushItems a; (b, xs ++ [x])
  | .prim .array_empty _ _ | .prim .list_nil _ [] => (none, [])
  | e => (some e, [])

/-- Whether a lambda is written as a block (`{ |x| e }`): its body is one `return`. -/
def blockBody? : RExpr → Option (List String × RExpr)
  | .lam _ _ ids [] [.ret _ e] => some (ids, e)
  | _ => none

/-- The text of a number literal, through `pass` forms (`int_of_nat 1`). -/
def numLit? : RExpr → Option String
  | .lit (.nat _) txt _ | .lit (.sint _ _) txt _ => some txt
  | .prim _ (.pass 0) [a] => numLit? a
  | _ => none

mutual
/-- The text of an expression in a statement at indentation `ind`, and its precedence level. -/
partial def pE (full : Bool) (ind : Nat) : RExpr → String × Nat
  | .var _ id => (id, 20)
  | .lit _ txt p => (txt, p)
  | .call _ txt as => (s!"{txt}({pArgs full ind as})", 19)
  | .apply f as =>
    let (s, p) := pE full ind f
    (s!"{paren full p 19 s}.({pArgs full ind as})", 19)
  | .coerce _ fn e => (s!"{fn}({exprText full ind e 1})", 19)
  | .field e _ txt => let (s, p) := pE full ind e; (s!"{paren full p 19 s}.{txt}", 19)
  | .construct _ _ how fs =>
    match how with
    | .sym txt => (txt, 20)
    | .new cls meth =>
      if fs.isEmpty then (s!"{cls}.{meth}", 19) else (s!"{cls}.{meth}({pKw full ind fs})", 19)
    | .with _ id meth copied =>
      let rest := fs.filter fun | .mk f _ _ => !copied.contains f
      if rest.isEmpty then (id, 20) else (s!"{id}.{meth}({pKw full ind rest})", 19)
  | .lam _ _ ids conv body =>
    let head := if ids.isEmpty then "->" else s!"->({", ".intercalate ids})"
    let pad1 := padOf (ind + 1)
    let convs := String.join (conv.map fun (id, fn) => s!"{pad1}{id} = {fn}({id})\n")
    match conv, body with
    | [], [.ret _ e] => (s!"{head} \{ {exprText full ind e 0} }", 20)
    | _, _ => (s!"{head} \{\n{convs}{pBlock full body (ind + 1)}{padOf ind}}", 20)
  | .prim _ form as =>
    match form with
    | .pass i => match as[i]? with
      | some a => pE full ind a
      | none => ("?", 20)
    | .tmpl ps own => (pPieces full ind as.toArray ps, own)
    | .consLit one many onto =>
      match as with
      | [h, t] =>
        let (xs, rest) := consItems t
        let items := (h :: xs).map (exprText full ind · 1)
        match rest, items with
        | none, [i] => (s!"{one}({i}, nil)", 19)
        | none, _ => (seqLit s!"{many}(" ")" items ind, 19)
        | some r, [i] => (s!"{one}({i}, {exprText full ind r 1})", 19)
        | some r, _ => (seqLit s!"{onto}(" ")" (items ++ [exprText full ind r 1]) ind, 19)
      | _ => ("?", 20)
    | .arrOfList =>
      match as with
      | [l] => (arrayLit ((consItems l).1.map (exprText full ind · 1)) ind, 20)
      | _ => ("?", 20)
    | .pushLit =>
      match as with
      | [a, x] =>
        let (base, xs) := pushItems a
        let items := (xs ++ [x]).map (exprText full ind · 1)
        let items := match base with
          | some b => ("*" ++ exprText full ind b 19) :: items
          | none => items
        (arrayLit items ind, 20)
      | _ => ("?", 20)

partial def exprText (full : Bool) (ind : Nat) (e : RExpr) (min : Nat) : String :=
  let (s, p) := pE full ind e
  paren full p min s

partial def pArgs (full : Bool) (ind : Nat) (as : List RExpr) : String :=
  ", ".intercalate (as.map (exprText full ind · 1))

/-- Keyword arguments, `f:` alone when the value is written `f`. -/
partial def pKw (full : Bool) (ind : Nat) (fs : List RField) : String :=
  ", ".intercalate (fs.map fun
    | .mk _ k e =>
      let v := exprText false ind e 1
      if !full && v == k then s!"{k}:" else s!"{k}: {exprText full ind e 1}")

partial def pPieces (full : Bool) (ind : Nat) (as : Array RExpr) (ps : List Piece) : String :=
  String.join (ps.map fun
    | .s t => t
    | .a i m => match as[i]? with
      | some a => exprText full ind a m
      | none => "?"
    | .aa i j m => match as[i]? with
      | some (.prim _ _ bs) => match bs[j]? with
        | some b => exprText full ind b m
        | none => "?"
      | _ => "?"
    | .neg i m => match as[i]? with
      | some a =>
        -- `-1` is read as one literal, in the parenthesised text too
        match numLit? a with
        | some txt => if txt.startsWith "-" then s!"-({txt})" else "-" ++ txt
        | none =>
          let (s, p) := pE full ind a
          let s := paren full p m s
          "-" ++ (if s.startsWith "-" then s!"({s})" else s)
      | none => "?"
    | .fn r meth extra f dot =>
      let recv := match as[r]? with
        | some a => exprText full ind a 19
        | none => "?"
      let ex := extra.map fun i => match as[i]? with
        | some a => exprText full ind a 1
        | none => "?"
      match as[f]?.bind blockBody? with
      | some (ids, e) =>
        let bps := if ids.isEmpty then "" else s!"|{", ".intercalate ids}| "
        let call := if ex.isEmpty then s!"{recv}{dot}{meth}" else s!"{recv}{dot}{meth}({", ".intercalate ex})"
        s!"{call} \{ {bps}{exprText full ind e 0} }"
      | none =>
        let fa := match as[f]? with
          | some a => "&" ++ exprText full ind a 19
          | none => "?"
        s!"{recv}.{meth}({", ".intercalate (ex ++ [fa])})"
    | .rfn head extra f =>
      let ex := extra.map fun i => match as[i]? with
        | some a => exprText full ind a 1
        | none => "?"
      match as[f]?.bind blockBody? with
      | some (ids, e) =>
        let bps := if ids.isEmpty then "" else s!"|{", ".intercalate ids}| "
        s!"{head}({", ".intercalate ex}) \{ {bps}{exprText full ind e 0} }"
      | none =>
        let fa := match as[f]? with
          | some a => "&" ++ exprText full ind a 19
          | none => "?"
        s!"{head}({", ".intercalate (ex ++ [fa])})")

/-- An `if`'s text at indentation `ind`: `unless` when the `then` block is empty, an
`else` that is one `if` with a `then` written `elsif`. -/
partial def pIf (full : Bool) (c : RExpr) (t e : List RStmt) (ind : Nat) : String :=
  let pad := padOf ind
  if t.isEmpty && e.isEmpty then "" else
  if t.isEmpty then
    s!"{pad}unless {exprText full ind c 0}\n{pBlock full e (ind + 1)}{pad}end\n"
  else
    let head := s!"{pad}if {exprText full ind c 0}\n{pBlock full t (ind + 1)}"
    head ++ pElse full e ind ++ s!"{pad}end\n"

partial def pElse (full : Bool) (e : List RStmt) (ind : Nat) : String :=
  let pad := padOf ind
  match e with
  | [] => ""
  | [.if_ c2 t2 e2] =>
    if t2.isEmpty then s!"{pad}else\n{pBlock full e (ind + 1)}"
    else s!"{pad}elsif {exprText full ind c2 0}\n{pBlock full t2 (ind + 1)}" ++ pElse full e2 ind
  | _ => s!"{pad}else\n{pBlock full e (ind + 1)}"

/-- The part of a two-way match for constructor `c`: its binding lines and body, the
default block, or `unreach`. -/
partial def twoWayPart (full : Bool) (x : String) (arms : List RArm) (dflt : Option (List RStmt))
    (c unreach : String) (ind : Nat) : String :=
  match arms.find? (fun | .mk n .. => n == c) with
  | some (.mk _ _ _ pre b) => pPre x pre ind ++ pBlock full b ind
  | none => match dflt with
    | some b => pBlock full b ind
    | none => s!"{padOf ind}{unreach}\n"

partial def pStmt (full : Bool) (s : RStmt) (ind : Nat) : String :=
  let pad := padOf ind
  match s with
  | .local _ id _ _ e => s!"{pad}{id} = {exprText full ind e 1}\n"
  | .declare .. => ""
  | .assign ts => s!"{pad}{", ".intercalate (ts.map (·.id))} = {pArgs full ind (ts.map (·.e))}\n"
  | .continue_ => s!"{pad}next\n"
  | .ret imp e => if imp then s!"{pad}{exprText full ind e 0}\n" else s!"{pad}return {exprText full ind e 0}\n"
  | .unreachable txt => s!"{pad}{txt}\n"
  | .loop fresh b =>
    if fresh then s!"{pad}loop do\n{pBlock full b (ind + 1)}{pad}end\n"
    else s!"{pad}while true\n{pBlock full b (ind + 1)}{pad}end\n"
  | .if_ c t e => pIf full c t e ind
  | .match_ sc _ arms dflt how =>
    let x := exprText full ind sc 19
    match how with
    | .twoWay a b sfx unreach =>
      let partA := twoWayPart full x arms dflt a unreach (ind + 1)
      let partB := twoWayPart full x arms dflt b unreach (ind + 1)
      let cond := s!"{x}{sfx}"
      if partA.isEmpty then s!"{pad}unless {cond}\n{partB}{pad}end\n"
      else if partB.isEmpty then s!"{pad}if {cond}\n{partA}{pad}end\n"
      else s!"{pad}if {cond}\n{partA}{pad}else\n{partB}{pad}end\n"
    | .dfltOnly unreach => match dflt with
      | some b => pBlock full b ind
      | none => s!"{pad}{unreach}\n"
    | .caseWhen bad ty =>
      let arms := String.join (arms.map fun
        | .mk _ _ pat pre b => s!"{pad}when {pat}\n" ++ pPre x pre (ind + 1) ++ pBlock full b (ind + 1))
      let els := match dflt with
        | some b => s!"{pad}else\n{pBlock full b (ind + 1)}"
        | none => s!"{pad}else\n{padOf (ind + 1)}{bad}({x}, {ty})\n"
      s!"{pad}case {x}\n{arms}{els}{pad}end\n"

/-- The lines binding an arm's fields, `id = x<sfx>`. -/
partial def pPre (x : String) (pre : List (String × String)) (ind : Nat) : String :=
  String.join (pre.map fun (id, sfx) => s!"{padOf ind}{id} = {x}{sfx}\n")

partial def pBlock (full : Bool) (b : List RStmt) (ind : Nat) : String :=
  String.join (b.map fun s => pStmt full s ind)
end

/-- The text of a body. -/
def blockText (b : List RStmt) (ind : Nat) : String := pBlock false b ind

/-- The text of an expression at precedence `min`, in a statement at indentation `ind`. -/
def exprAt (e : RExpr) (ind min : Nat) : String := exprText false ind e min

/-- The fully parenthesised text of a body (`tests/rb-ast` compares Prism's parse of
the printed text with Prism's parse of this one, parentheses dropped). -/
def canonText (b : List RStmt) (ind : Nat) : String := pBlock true b ind

end Leanto.Backend.Ruby.Ast
