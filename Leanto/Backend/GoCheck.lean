import Leanto.Backend.GoAst
import Leanto.Backend.RustCheck

/-!
# The checker that accepts a Go tree for an IR function

The Go backend builds its tree with unproved code (`Go.gexpr`, `Go.gstmt`,
which read types and choose spellings) and this file is the small part that is
proved: `chkFn` compares the finished tree with the IR declaration it claims to
implement, node by node, and says yes only when they are the same program up
to spelling (`GoE`) and layout. `Correctness/Target/Go/Check.lean` proves that
when it says yes, the tree evaluates (`Correctness/Target/Go/Sem.lean`) exactly
as the IR does, in every state.

The type, literal and parameter comparisons are the Rust checker's
(`Leanto/Backend/RustCheck.lean`): they compare IR objects, not trees.

`capturesOk` is the condition under which the semantics' closures are Go's: a
Go function literal shares the variables it captures with the function around
it (Go spec, "Function literals"), the IR's closure copies them; the two agree
when no captured variable is assigned.
-/

namespace Leanto.Backend.Go.Ast

open Leanto.IR
open Leanto.Backend.Rust.Ast (tyEq tysEq litEq paramsEq)
open Lean (Name)

mutual
/-- The tree `r` is the expression `e`. -/
def chkE : GExpr → Expr → Bool
  | .var x _, .var y => x == y
  | .lit l _, .lit m => litEq l m
  | .call f _ as, .call g bs => f == g && chkEs as bs
  | .prim op _ as, .prim op' bs => decide (op = op') && chkEs as bs
  | .field r f _, .field e g => f == g && chkE r e
  | .construct t c _ fs, .construct t' c' as => t == t' && c == c' && chkFs fs as
  | .apply f _ as, .apply g bs => chkE f g && chkEs as bs
  | .lam ps r b _, .lambda ps' r' b' => paramsEq ps ps' && tyEq r r' && chkB b b'
  | _, _ => false

def chkEs : List GExpr → List Expr → Bool
  | [], [] => true
  | r :: rs, e :: es => chkE r e && chkEs rs es
  | _, _ => false

def chkFs : List GField → List (String × Expr) → Bool
  | [], [] => true
  | .mk f r :: rs, (n, e) :: es => f == n && chkE r e && chkFs rs es
  | _, _ => false

def chkAssign : List GAssign → List (String × Expr) → Bool
  | [], [] => true
  | .mk x _ r :: ts, (n, e) :: us => x == n && chkE r e && chkAssign ts us
  | _, _ => false

/-- The statement `s` is the IR statement `st`. -/
def chkS : GStmt → Stmt → Bool
  | .let_ x _ ty m _ e, .let_ n ty' e' => !m && x == n && tyEq ty ty' && chkE e e'
  | .let_ x _ ty m _ e, .var_ n ty' e' => m && x == n && tyEq ty ty' && chkE e e'
  | .declare x _ ty _, .declare n ty' => x == n && tyEq ty ty'
  | .assign ts, .assign us => chkAssign ts us
  | .if_ c t e _, .if_ c' t' e' => chkE c c' && chkB t t' && chkB e e'
  | .loop b, .loop b' => chkB b b'
  | .continue_, .continue_ => true
  | .ret e, .return_ e' => chkE e e'
  | .unreachable _, .unreachable_ => true
  | .match_ r ty arms d _ _, .match_ e ty' arms' d' =>
    chkE r e && tyEq ty ty' && chkArms arms arms' && chkD d d'
  | _, _ => false

def chkArms : List GArm → List Arm → Bool
  | [], [] => true
  | .mk c bs _ _ b :: rs, .mk c' bs' b' :: es => c == c' && bs == bs' && chkB b b' && chkArms rs es
  | _, _ => false

def chkD : Option (List GStmt) → Option (List Stmt) → Bool
  | none, none => true
  | some b, some b' => chkB b b'
  | _, _ => false

def chkB : List GStmt → List Stmt → Bool
  | [], [] => true
  | s :: ss, st :: sts => chkS s st && chkB ss sts
  | _, _ => false
end

/-- The function tree `gf` is the declaration `d`. -/
def chkFn (gf : GFn) (d : FnDecl) : Bool :=
  gf.name == d.name && gf.params.length == d.params.length &&
  (gf.params.zip d.params).all (fun ((a, s), (b, t)) => a == b && tyEq s t) &&
  tyEq gf.ret d.ret && chkB gf.body d.body

/-! ## Captured variables -/

mutual
/-- The locals an expression reads, and the locals the lambdas in it capture
(read and do not bind themselves). -/
partial def readsE : Expr → List String
  | .var n => [n]
  | .lit _ => []
  | .call _ as | .prim _ as => as.flatMap readsE
  | .apply f as => readsE f ++ as.flatMap readsE
  | .field e _ => readsE e
  | .construct _ _ fs => fs.flatMap (readsE ·.2)
  | .lambda _ _ b => readsB b

partial def readsB (b : List Stmt) : List String := b.flatMap fun
  | .let_ _ _ e | .var_ _ _ e | .return_ e => readsE e
  | .assign ts => ts.flatMap (readsE ·.2)
  | .match_ sc _ arms d => readsE sc ++ arms.flatMap (fun | .mk _ _ b => readsB b) ++ (d.map readsB).getD []
  | .if_ c t e => readsE c ++ readsB t ++ readsB e
  | .loop b => readsB b
  | _ => []
end

/-- The locals a block binds (lets, declarations, variables, match bindings), at any depth. -/
partial def bindsB (b : List Stmt) : List String := b.flatMap fun
  | .let_ n _ _ | .var_ n _ _ | .declare n _ => [n]
  | .match_ _ _ arms d => arms.flatMap (fun | .mk _ bs b => bs.map (·.2) ++ bindsB b) ++ (d.map bindsB).getD []
  | .if_ _ t e => bindsB t ++ bindsB e
  | .loop b => bindsB b
  | _ => []

mutual
/-- The locals assigned anywhere in an expression (inside lambdas too). -/
partial def assignedE : Expr → List String
  | .call _ as | .prim _ as => as.flatMap assignedE
  | .apply f as => assignedE f ++ as.flatMap assignedE
  | .field e _ => assignedE e
  | .construct _ _ fs => fs.flatMap (assignedE ·.2)
  | .lambda _ _ b => assignedB b
  | _ => []

partial def assignedB (b : List Stmt) : List String := b.flatMap fun
  | .let_ _ _ e | .var_ _ _ e | .return_ e => assignedE e
  | .assign ts => ts.map (·.1) ++ ts.flatMap (assignedE ·.2)
  | .match_ sc _ arms d => assignedE sc ++ arms.flatMap (fun | .mk _ _ b => assignedB b) ++ (d.map assignedB).getD []
  | .if_ c t e => assignedE c ++ assignedB t ++ assignedB e
  | .loop b => assignedB b
  | _ => []
end

mutual
/-- What each lambda in an expression captures: the locals it reads and does not bind. -/
partial def capturesE : Expr → List String
  | .call _ as | .prim _ as => as.flatMap capturesE
  | .apply f as => capturesE f ++ as.flatMap capturesE
  | .field e _ => capturesE e
  | .construct _ _ fs => fs.flatMap (capturesE ·.2)
  | .lambda ps _ b =>
    let own := ps.map (·.1) ++ bindsB b
    (readsB b).filter (!own.contains ·) ++ capturesB b
  | _ => []

partial def capturesB (b : List Stmt) : List String := b.flatMap fun
  | .let_ _ _ e | .var_ _ _ e | .return_ e => capturesE e
  | .assign ts => ts.flatMap (capturesE ·.2)
  | .match_ sc _ arms d => capturesE sc ++ arms.flatMap (fun | .mk _ _ b => capturesB b) ++ (d.map capturesB).getD []
  | .if_ c t e => capturesE c ++ capturesB t ++ capturesB e
  | .loop b => capturesB b
  | _ => []
end

/-- No function literal in `d` captures a variable that `d` assigns: Go's
shared captures and the IR's copied ones then cannot be told apart. -/
def capturesOk (d : FnDecl) : Bool :=
  let assigned := assignedB d.body
  (capturesB d.body).all (!assigned.contains ·)

end Leanto.Backend.Go.Ast
