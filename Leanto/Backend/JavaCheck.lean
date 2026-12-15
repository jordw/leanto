import Leanto.Backend.JavaAst
import Leanto.Backend.RustCheck

/-!
# The checker that accepts a Java AST for an IR function

The Java backend builds its tree with unproved code (`Java.bBlock`, which reads
types, boxing, the locals lambdas capture and Error Prone's preferences) and
this file is the small part that is proved: `chkFn` compares the finished tree
with the IR it claims to implement, node by node, and says yes only when they
are the same program up to what Java adds (an unboxing cast, spelling, a
copy of a captured local, a `switch` written as an expression, the `continue`
that ends a loop body left unwritten). `Correctness/Target/Java/Check.lean`
proves that when it says yes, the tree evaluates
(`Correctness/Target/Java/Sem.lean`) exactly as the IR does, in every state.

The type and literal comparisons are Rust's (`Leanto.Backend.Rust.Ast.tyEq`,
`litEq`, `paramsEq`): they compare IR values and know nothing of Rust.
-/

namespace Leanto.Backend.Java.Ast

open Leanto.IR
open Lean (Name)
open Leanto.Backend.Rust.Ast (tyEq litEq paramsEq)

mutual
/-- The tree `j` is the expression `e`, with Java's decorations on. -/
def chkE : JExpr → Expr → Bool
  | .cast _ j, e => chkE j e
  | .var x _, .var y => x == y
  | .known x _, .var y => x == y
  | .lit l _ _, .lit m => litEq l m
  | .call f _ as, .call g bs => f == g && chkEs as bs
  | .prim op _ as, .prim op' bs => decide (op = op') && chkEs as bs
  | .field j f _, .field e g => f == g && chkE j e
  | .construct t c _ _ fs, .construct t' c' as => t == t' && c == c' && chkFs fs as
  | .apply f _ as, .apply g bs => chkE f g && chkEs as bs
  | .lam ps r b _, .lambda ps' r' b' => paramsEq ps ps' && tyEq r r' && chkB b b'
  | _, _ => false

def chkEs : List JExpr → List Expr → Bool
  | [], [] => true
  | j :: js, e :: es => chkE j e && chkEs js es
  | _, _ => false

def chkFs : List JField → List (String × Expr) → Bool
  | [], [] => true
  | .mk f j :: js, (n, e) :: es => f == n && chkE j e && chkFs js es
  | _, _ => false

def chkAssign : List JAssign → List (String × Expr) → Bool
  | [], [] => true
  | t :: ts, (n, e) :: us => t.x == n && chkE t.e e && chkAssign ts us
  | _, _ => false

/-- The statement `s` is the IR statement `st`. -/
def chkS : JStmt → Stmt → Bool
  | .pre _ s, st => chkS s st
  | .local x _ ty m _ e, .let_ n ty' e' => !m && x == n && tyEq ty ty' && chkE e e'
  | .local x _ ty m _ e, .var_ n ty' e' => m && x == n && tyEq ty ty' && chkE e e'
  | .declare x _ ty _, .declare n ty' => x == n && tyEq ty ty'
  | .assign ts, .assign us => chkAssign ts us
  | .if_ c t e, .if_ c' t' e' => chkE c c' && chkB t t' && chkB e e'
  | .ifNot c _ t e, .if_ c' t' e' => chkE c c' && chkB t t' && chkB e e'
  | .loop b, .loop b' => chkB b b'
  | .continue_ _, .continue_ => true
  | .ret e, .return_ e' => chkE e e'
  | .unreachable _, .unreachable_ => true
  | .match_ j ty arms d _, .match_ e ty' arms' d' => chkE j e && tyEq ty ty' && chkArms arms arms' && chkD d d'
  | _, _ => false

def chkArms : List JArm → List Arm → Bool
  | [], [] => true
  | .mk c bs _ _ b :: js, .mk c' bs' b' :: es => c == c' && bs == bs' && chkB b b' && chkArms js es
  | _, _ => false

def chkD : Option (List JStmt) → Option (List Stmt) → Bool
  | none, none => true
  | some b, some b' => chkB b b'
  | _, _ => false

def chkB : List JStmt → List Stmt → Bool
  | [], [] => true
  | s :: ss, st :: sts => chkS s st && chkB ss sts
  | _, _ => false
end

/-! ## What the printer leaves out

Two parts of a tree are not written: a `continue_ true`, and the `t` of an
`ifNot`. Java falls off the end of a loop body into the next iteration, which is
what the `continue` that ends it does; so an unwritten `continue` is right only
as the last statement on a path through a loop body (`tail`), and the `t` of an
`ifNot` only when it is empty or that `continue` (`silentOk`). This is a check of
the printer's trust, not of meaning: the proofs do not use it. -/

mutual
def silentOkE : JExpr → Bool
  | .cast _ e => silentOkE e
  | .call _ _ as | .prim _ _ as => silentOkEs as
  | .field e _ _ => silentOkE e
  | .construct _ _ _ _ fs => silentOkFs fs
  | .lam _ _ b _ => silentOkB false b
  | .apply f _ as => silentOkE f && silentOkEs as
  | .var .. | .known .. | .lit .. => true

def silentOkEs : List JExpr → Bool
  | [] => true
  | e :: es => silentOkE e && silentOkEs es

def silentOkFs : List JField → Bool
  | [] => true
  | .mk _ e :: fs => silentOkE e && silentOkFs fs

def silentOkAs : List JAssign → Bool
  | [] => true
  | .mk _ _ _ e :: ts => silentOkE e && silentOkAs ts

/-- `tail`: the statement is the last on its path through a loop body. -/
def silentOkS (tail : Bool) : JStmt → Bool
  | .pre _ s => silentOkS tail s
  | .local _ _ _ _ _ e | .ret e => silentOkE e
  | .declare .. | .unreachable _ => true
  | .assign ts => silentOkAs ts
  | .if_ c t e => silentOkE c && silentOkB tail t && silentOkB tail e
  | .ifNot c _ t e => silentOkE c && silentT tail t && silentOkB tail e
  | .loop b => silentOkB true b
  | .continue_ silent => !silent || tail
  | .match_ sc _ arms d _ => silentOkE sc && silentOkArms tail arms && silentOkD tail d

/-- The unwritten `t` of an `ifNot`: empty, or the `continue` that ends a loop body. -/
def silentT (tail : Bool) : List JStmt → Bool
  | [] => true
  | [.continue_ true] => tail
  | _ => false

def silentOkArms (tail : Bool) : List JArm → Bool
  | [] => true
  | .mk _ _ _ _ b :: as => silentOkB tail b && silentOkArms tail as

def silentOkD (tail : Bool) : Option (List JStmt) → Bool
  | none => true
  | some b => silentOkB tail b

/-- A block: only its last statement keeps `tail`. -/
def silentOkB (tail : Bool) : List JStmt → Bool
  | [] => true
  | [s] => silentOkS tail s
  | s :: ss => silentOkS false s && silentOkB tail ss
end

/-- The function tree `jf` is the declaration `d`, and what it does not write is
what Java does without it (`silentOkB`). -/
def chkFn (jf : JFn) (d : FnDecl) : Bool :=
  jf.name == d.name && paramsEq jf.params d.params && tyEq jf.ret d.ret && chkB jf.body d.body &&
    silentOkB false jf.body

end Leanto.Backend.Java.Ast
