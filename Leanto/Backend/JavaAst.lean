import Leanto.IR

/-!
# A Lean AST for the Java leanto emits in function bodies, and its printer

`Leanto/Backend/Java.lean` builds this tree from the Core IR (`bBlock`, the
only path a function body takes to text), `Correctness/Target/Java/` gives it a
value semantics and proves a checker (`Leanto.Backend.Java.Ast.chkFn`,
Leanto/Backend/JavaCheck.lean) sound against the IR evaluator, and the printer
below turns it into text. The printer is deliberately dumb: it adds
parentheses by operator precedence, indentation and line breaks, and never
looks at a type or at what a primitive means.

**Shape.** The tree is IR-shaped, as Rust's is (Leanto/Backend/RustAst.lean):
one `JStmt` for each IR statement, one `JExpr` for each IR expression, wrapped
in the decorations Java adds (an unboxing cast `(long) e`). What an operation
*means* is carried by the IR primitive it implements (`op`), what it *looks
like* by its `Form`: the spelling is the trust boundary between the Lean
primitive and the Java operator, JDK method or runtime function that
implements it (`runtime/java/leanto/rt`, Correctness/Runtime/Java*.lean), and
the check that the text is the tree's is `tests/java-ast` (the text parsed back
with javac's own parser and compared with the tree's fully parenthesised form,
`canon`).

**Names.** A local is `var x id`: `x` is the IR local, `id` how it is written
(Java keywords escaped, locals made unique, `xNow` for a copy a lambda
captures). A call is `call f id`: `f` is the IR function, `id` how it is
written (`g_unchecked`, the body of an exported function's checked entry).
-/

namespace Leanto.Backend.Java.Ast

open Leanto.IR
open Lean (Name)

/-- A piece of a template: text, or an argument printed at least at a precedence. -/
inductive Piece where
  | s (txt : String)
  /-- argument `i`, parenthesised when its precedence is below `min` -/
  | a (i min : Nat)
  /-- argument `j` of argument `i` (a primitive node): the spelling of two
  nested primitives as one (`a.compareTo(b) >= 0` for `bool_not (nat_lt a b)`) -/
  | aa (i j min : Nat)
  /-- argument `i` below `min`, and also an `&&` (precedence 5) in parentheses:
  an operand of `||`, as Error Prone asks (OperatorPrecedence) -/
  | or (i min : Nat)
  deriving Inhabited, BEq, Repr

/-- How a primitive is written. -/
inductive Form where
  /-- Pieces of text and arguments (by position), with the precedence of the whole. -/
  | tmpl (ps : List Piece) (own : Nat)
  /-- Argument `i` alone, at its own precedence (`int_of_nat`, a frozen array, `x == true`). -/
  | pass (i : Nat)
  deriving Inhabited, BEq, Repr

mutual
/-- A Java expression. -/
inductive JExpr where
  | var (x id : String)
  /-- A boolean local whose value the enclosing `if` decided, written as that value
  (`if (x) { return x; }` is `return true`: Error Prone, AlreadyChecked). -/
  | known (x : String) (b : Bool)
  /-- A literal: `l` is its value, `txt` how it is written, `prec` its level. -/
  | lit (l : Lit) (txt : String) (prec : Nat)
  /-- `(ty) e`: an unboxing cast; it denotes the value. -/
  | cast (ty : String) (e : JExpr)
  /-- A call of a user function, written `id(args)`. -/
  | call (f : Name) (id : String) (args : List JExpr)
  /-- An operator, JDK method or runtime function that implements `op`. -/
  | prim (op : IR.Prim) (form : Form) (args : List JExpr)
  /-- A record component: `e.txt()`; `f` is the IR field. -/
  | field (e : JExpr) (f : String) (txt : String)
  /-- A structure value or a constructor: `new head(v, …)` in the record's
  component order, or `head` alone (an enum constant) when `isNew` is false. -/
  | construct (ty : Name) (ctor : String) (head : String) (isNew : Bool) (fs : List JField)
  /-- A function value: a lambda of the IR parameters `ps` and result `ret`, its
  body the tree `body`; `head` is `(T a, U b) ->`. -/
  | lam (ps : List (String × Ty)) (ret : Ty) (body : List JStmt) (head : String)
  /-- A call of a function value: `f.m(args)` (`apply`, or `get` for none). -/
  | apply (f : JExpr) (m : String) (args : List JExpr)
  deriving Inhabited

/-- One component of a `construct`: the IR field `f`. -/
inductive JField where
  | mk (f : String) (e : JExpr)

/-- One target of a simultaneous assignment: the IR local `x`, written `id`;
`tmp`: (its type, a temporary) when the value reads a target assigned before it
and is computed first. -/
inductive JAssign where
  | mk (x id : String) (tmp : Option (String × String)) (e : JExpr)

inductive JStmt where
  /-- `T id = e;` (`mut_`: the IR's `var_`, a local that is reassigned) -/
  | local (x id : String) (ty : Ty) (mut_ : Bool) (tyTxt : String) (e : JExpr)
  /-- `T id;` -/
  | declare (x id : String) (ty : Ty) (tyTxt : String)
  /-- The targets assigned at once: the temporaries first, then each target in order. -/
  | assign (ts : List JAssign)
  /-- `if (c) { t } else { e }`; an `else` that is one `if` is written `else if`. -/
  | if_ (c : JExpr) (t e : List JStmt)
  /-- `if (!c) { e }`, the IR's `if c { t } else { e }` with nothing written for
  `t` (empty, or the `continue` that ends a loop body, `continue_ true`). The
  condition is written as the primitive node `bool_not c` with the form `nform`,
  as Java negates (`!=`, `>=`, `!`). -/
  | ifNot (c : JExpr) (nform : Form) (t e : List JStmt)
  /-- `while (true) { body }` -/
  | loop (body : List JStmt)
  /-- `continue;`, not written when `silent` (the last statement of a loop body). -/
  | continue_ (silent : Bool)
  /-- `return e;` -/
  | ret (e : JExpr)
  /-- `throw Rt.unreachable();`, `txt` the call. -/
  | unreachable (txt : String)
  /-- A `match`: how it is written is `how`. -/
  | match_ (scrut : JExpr) (ty : Ty) (arms : List JArm) (dflt : Option (List JStmt)) (how : JMatch)
  /-- Lines written before the statement: copies of reassigned locals its
  lambdas capture (`T xNow = x;`), which the statement reads as `xNow`. -/
  | pre (lines : List String) (s : JStmt)

/-- One arm: the IR arm for constructor `ctor` binding `binds` (field, local);
`pat` its `case` pattern, `pre` the lines that bind the fields the body uses
(`T h = xs.getFirst();`). -/
inductive JArm where
  | mk (ctor : String) (binds : List (String × String)) (pat : String) (pre : List String) (body : List JStmt)

/-- How a `match` is written. -/
inductive JMatch where
  /-- `if (x<sfx>) { arm a } else { arm b }` (a list or an option); a missing arm is
  the default block, or `throw <unreach>;`. -/
  | twoWay (a b sfx unreach : String)
  /-- `switch (x) { case P -> … }`. `mode`: `some none` written `return switch`,
  `some (some v)` written `v = switch`, the arms ending in `yield`; `enumDflt`:
  the `default -> throw …;` arm a statement switch on an enum ends with. -/
  | switch_ (mode : Option (Option String)) (enumDflt : Option String) (unreach : String)
  /-- `return switch (x) { case C -> e; … }`: every arm one `return e`. -/
  | enumRet
  /-- No arm: the default block alone, or `throw <unreach>;`. -/
  | dfltOnly (unreach : String)
end

instance : Inhabited JStmt := ⟨.continue_ false⟩

def JAssign.x : JAssign → String | .mk x _ _ _ => x
def JAssign.id : JAssign → String | .mk _ id _ _ => id
def JAssign.e : JAssign → JExpr | .mk _ _ _ e => e

structure JFn where
  name : Name
  params : List (String × Ty)
  ret : Ty
  body : List JStmt
  deriving Inhabited

/-! ## The printer

`full`: every argument of a template, call or method in parentheses
(`canon`); the text javac parses back is compared with it, parentheses
dropped, by `tests/java-ast`. -/

def padOf (ind : Nat) : String := String.join (List.replicate ind "  ")

def paren (full : Bool) (p min : Nat) (s : String) : String :=
  if full || p < min then s!"({s})" else s

mutual
/-- The text of an expression at indentation `ind` and its precedence level. -/
partial def pE (full : Bool) (ind : Nat) : JExpr → String × Nat
  | .var _ id => (id, 20)
  | .known _ b => (toString b, 20)
  | .lit _ txt p => (txt, p)
  | .cast ty e => let (s, p) := pE full ind e; (s!"({ty}) {paren full p 17 s}", 17)
  | .call _ id as => (s!"{id}({pArgs full ind as})", 19)
  | .apply f m as =>
    let (s, p) := pE full ind f
    (s!"{paren full p 19 s}.{m}({pArgs full ind as})", 19)
  | .field e _ txt => let (s, p) := pE full ind e; (s!"{paren full p 19 s}.{txt}()", 19)
  | .construct _ _ head isNew fs =>
    if !isNew then (head, 19)
    else (s!"new {head}({pArgs full ind (fs.map fun | .mk _ e => e)})", 19)
  | .lam _ _ body head =>
    match body with
    | [.ret e] => let (s, p) := pE full ind e; (s!"{head} {paren full p 2 s}", 2)
    | _ => (s!"{head} \{\n{pBlock full body (ind + 1)}{padOf ind}}", 2)
  | .prim _ form as =>
    match form with
    | .pass i => match as[i]? with
      | some a => pE full ind a
      | none => ("?", 20)
    | .tmpl ps own => (pPieces full ind as.toArray ps, own)

partial def pArgs (full : Bool) (ind : Nat) (as : List JExpr) : String :=
  ", ".intercalate (as.map fun a => let (s, p) := pE full ind a; paren full p 1 s)

partial def pPieces (full : Bool) (ind : Nat) (as : Array JExpr) (ps : List Piece) : String :=
  String.join (ps.map fun
    | .s t => t
    | .a i m => match as[i]? with
      | some a => let (s, p) := pE full ind a; paren full p m s
      | none => "?"
    | .aa i j m => match as[i]? with
      | some (.prim _ _ bs) => match bs[j]? with
        | some b => let (s, p) := pE full ind b; paren full p m s
        | none => "?"
      | some (.cast _ (.prim _ _ bs)) => match bs[j]? with
        | some b => let (s, p) := pE full ind b; paren full p m s
        | none => "?"
      | _ => "?"
    | .or i m => match as[i]? with
      | some a => let (s, p) := pE full ind a; if p == 5 then s!"({s})" else paren full p m s
      | none => "?")

partial def exprText (full : Bool) (ind : Nat) (e : JExpr) (min : Nat) : String :=
  let (s, p) := pE full ind e
  paren full p min s

/-- An `if` as text starting at the current column (no padding, no newline). -/
partial def pIf (full : Bool) (s : JStmt) (ind : Nat) : String :=
  let pad := padOf ind
  match s with
  | .ifNot c nform _ e => s!"if ({exprText full ind (.prim .bool_not nform [c]) 0}) \{\n{pBlock full e (ind + 1)}{pad}}"
  | .if_ c t e =>
    let head := s!"if ({exprText full ind c 0}) \{\n{pBlock full t (ind + 1)}{pad}}"
    match e with
    | [] => head
    | [s2@(.if_ ..)] | [s2@(.ifNot ..)] => s!"{head} else {pIf full s2 ind}"
    | _ => s!"{head} else \{\n{pBlock full e (ind + 1)}{pad}}"
  | _ => "?"

/-- The arm of a two-way match for constructor `c`: its lines and body, or the
default block, or `throw`. -/
partial def twoWayArm (full : Bool) (arms : List JArm) (dflt : Option (List JStmt)) (c unreach : String) (ind : Nat) : String :=
  match arms.find? (fun | .mk n .. => n == c) with
  | some (.mk _ _ _ pre b) => String.join (pre.map fun l => s!"{padOf ind}{l}\n") ++ pBlock full b ind
  | none => match dflt with
    | some b => pBlock full b ind
    | none => s!"{padOf ind}throw {unreach};\n"

/-- An arm of a `switch` expression: its value, or a block that yields it. -/
partial def armBody (full : Bool) (mode : Option (Option String)) (unreach : String) (b : List JStmt) (ind : Nat) : String :=
  let pad1 := padOf (ind + 1)
  let pad2 := padOf (ind + 2)
  let nested : Option String := match b, mode with
    | [m@(.match_ ..)], some none =>
      let s := pStmt full m (ind + 1)
      -- `return switch (…) {…};` without its `return ` and `;`
      let cs := s.toList.drop (pad1.length + "return ".length)
      some (String.ofList (cs.take (cs.length - 2)) ++ ";")
    | _, _ => none
  match nested with
  | some s => s
  | none =>
    -- the `continue` that ends a loop body is not written (`continue_ true`)
    let b := (b.reverse.dropWhile fun | .continue_ true => true | _ => false).reverse
    let last := match b.getLast? with
      | some (.ret e) => s!"yield {exprText full ind e 1}"
      | some (.assign [t]) => s!"yield {exprText full ind t.e 1}"
      | _ => s!"throw {unreach}"
    let init := b.dropLast
    if init.isEmpty then ((last.dropPrefix "yield ").toString) ++ ";"
    else s!"\{\n{pBlock full init (ind + 2)}{pad2}{last};\n{pad1}}"

partial def pStmt (full : Bool) (s : JStmt) (ind : Nat) : String :=
  let pad := padOf ind
  match s with
  | .pre ls s => String.join (ls.map fun l => s!"{pad}{l}\n") ++ pStmt full s ind
  | .local _ id _ _ tyTxt e => s!"{pad}{tyTxt} {id} = {exprText full ind e 1};\n"
  | .declare _ id _ tyTxt => s!"{pad}{tyTxt} {id};\n"
  | .assign ts =>
    let temps := String.join (ts.map fun
      | .mk _ _ (some (ty, tmp)) e => s!"{pad}{ty} {tmp} = {exprText full ind e 1};\n"
      | _ => "")
    let sets := String.join (ts.map fun
      | .mk _ id (some (_, tmp)) _ => s!"{pad}{id} = {tmp};\n"
      | .mk _ id none e => s!"{pad}{id} = {exprText full ind e 1};\n")
    temps ++ sets
  | .continue_ silent => if silent then "" else s!"{pad}continue;\n"
  | .ret e => s!"{pad}return {exprText full ind e 0};\n"
  | .unreachable txt => s!"{pad}throw {txt};\n"
  | .loop b => s!"{pad}while (true) \{\n{pBlock full b (ind + 1)}{pad}}\n"
  | .if_ .. | .ifNot .. => s!"{pad}{pIf full s ind}\n"
  | .match_ sc _ arms dflt how =>
    let x := exprText full ind sc 19
    let pad1 := pad ++ "  "
    match how with
    | .twoWay a b sfx unreach =>
      s!"{pad}if ({x}{sfx}) \{\n{twoWayArm full arms dflt a unreach (ind + 1)}{pad}} else \{\n{twoWayArm full arms dflt b unreach (ind + 1)}{pad}}\n"
    | .dfltOnly unreach => match dflt with
      | some b => pBlock full b ind
      | none => s!"{pad}throw {unreach};\n"
    | .enumRet =>
      let line (pat : String) (b : List JStmt) : String := match b with
        | [.ret e] => s!"{pad1}case {pat} -> {exprText full ind e 1};\n"
        | _ => s!"{pad1}case {pat} -> ?;\n"
      let ds := match dflt with
        | some [.ret e] => s!"{pad1}default -> {exprText full ind e 1};\n"
        | _ => ""
      s!"{pad}return switch ({x}) \{\n{String.join (arms.map fun | .mk _ _ pat _ b => line pat b)}{ds}{pad}};\n"
    | .switch_ mode enumDflt unreach =>
      let head := match mode with
        | some none => s!"{pad}return switch ({x}) \{\n"
        | some (some v) => s!"{pad}{v} = switch ({x}) \{\n"
        | none => s!"{pad}switch ({x}) \{\n"
      let close := if mode.isSome then s!"{pad}};\n" else s!"{pad}}\n"
      let arm (pat : String) (b : List JStmt) : String :=
        if mode.isSome then s!"{pad1}case {pat} -> {armBody full mode unreach b ind}\n"
        else s!"{pad1}case {pat} -> \{\n{pBlock full b (ind + 2)}{pad1}}\n"
      let ds := match dflt with
        | some b =>
          if mode.isSome then s!"{pad1}default -> {armBody full mode unreach b ind}\n"
          else s!"{pad1}default -> \{\n{pBlock full b (ind + 2)}{pad1}}\n"
        | none => match enumDflt with
          | some t => s!"{pad1}default -> throw {t};\n"
          | none => ""
      head ++ String.join (arms.map fun | .mk _ _ pat _ b => arm pat b) ++ ds ++ close

partial def pBlock (full : Bool) (b : List JStmt) (ind : Nat) : String :=
  String.join (b.map fun s => pStmt full s ind)
end

/-- The text of a body. -/
def blockText (b : List JStmt) (ind : Nat) : String := pBlock false b ind

/-- The fully parenthesised text of a body (`tests/java-ast` compares javac's
parse of the printed text with javac's parse of this one, parentheses dropped). -/
def canonText (b : List JStmt) (ind : Nat) : String := pBlock true b ind

end Leanto.Backend.Java.Ast
