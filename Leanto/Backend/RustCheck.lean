import Leanto.Backend.RustAst

/-!
# The checker that accepts a Rust AST for an IR function

The Rust backend builds its tree with unproved code (`Rust.buildBody`, which
reads types, borrow modes and the ownership analysis) and this file is the
small part that is proved: `chkFn` compares the finished tree with the IR it
claims to implement, node by node, and says yes only when they are the same
program up to what Rust adds (`.clone()`, `&`, `*`, spelling, `x += k`, the
tail expression). `Correctness/Target/Rust/Check.lean` proves that when it says
yes, the tree evaluates (`Correctness/Target/Rust/Sem.lean`) exactly as the IR
does, in every state.

The IR it is compared with has had the ownership annotations of
`Rust.liveBlock` erased (`eraseS`): a read wrapped in `&keep` is the read, and
a closure wrapped in `&lam` is the closure. That is the model: a clone, a move
and a borrow denote the value they are applied to (values are immutable), and
rustc's borrow checker is trusted to reject a move that would be used again.
-/

namespace Leanto.Backend.Rust.Ast

open Leanto.IR
open Lean (Name)

mutual
/-- Equality of types, by hand (`Ty` is nested, so `DecidableEq` cannot be derived). -/
def tyEq : Ty → Ty → Bool
  | .nat, .nat | .int, .int | .bool, .bool | .string, .string | .unit, .unit
  | .float, .float | .char, .char | .index, .index | .strBuf, .strBuf => true
  | .uint a, .uint b => a == b
  | .sint a, .sint b => a == b
  | .list a, .list b | .array a, .array b | .option a, .option b => tyEq a b
  | .except a c, .except b d | .prod a c, .prod b d | .map a c, .map b d
  | .tmap a c, .tmap b d => tyEq a b && tyEq c d
  | .fn as r, .fn bs s => tysEq as bs && tyEq r s
  | .named n as, .named m bs => n == m && tysEq as bs
  | .var a, .var b => a == b
  | .bounded a, .bounded b => a == b
  | _, _ => false

def tysEq : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => tyEq a b && tysEq as bs
  | _, _ => false
end

def litEq : Lit → Lit → Bool
  | .nat a, .nat b => a == b
  | .str a, .str b => a == b
  | .char a, .char b => a == b
  | .bool a, .bool b => a == b
  | .unit, .unit => true
  | .sint a x, .sint b y => a == b && x == y
  | .float a, .float b => a == b
  | _, _ => false

def paramsEq : List (String × Ty) → List (String × Ty) → Bool
  | [], [] => true
  | (a, s) :: as, (b, t) :: bs => a == b && tyEq s t && paramsEq as bs
  | _, _ => false

/-! ## The IR without ownership annotations -/

mutual
def eraseE : Expr → Expr
  | .prim .«&keep» [e] => eraseE e
  | .prim .«&lam» [_, l] => eraseE l
  | .prim op as => .prim op (eraseEs as)
  | .var n => .var n
  | .lit l => .lit l
  | .call f as => .call f (eraseEs as)
  | .apply f as => .apply (eraseE f) (eraseEs as)
  | .field e f => .field (eraseE e) f
  | .construct t c as => .construct t c (eraseFs as)
  | .lambda ps r b => .lambda ps r (eraseB b)

def eraseEs : List Expr → List Expr
  | [] => []
  | e :: es => eraseE e :: eraseEs es

def eraseFs : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: es => (n, eraseE e) :: eraseFs es

def eraseArms : List Arm → List Arm
  | [] => []
  | .mk c bs b :: as => .mk c bs (eraseB b) :: eraseArms as

def eraseS : Stmt → Stmt
  | .let_ n t e => .let_ n t (eraseE e)
  | .declare n t => .declare n t
  | .var_ n t e => .var_ n t (eraseE e)
  | .assign ts => .assign (eraseFs ts)
  | .match_ sc t arms d => .match_ (eraseE sc) t (eraseArms arms) (eraseD d)
  | .if_ c t e => .if_ (eraseE c) (eraseB t) (eraseB e)
  | .loop b => .loop (eraseB b)
  | .continue_ => .continue_
  | .return_ e => .return_ (eraseE e)
  | .unreachable_ => .unreachable_

def eraseD : Option (List Stmt) → Option (List Stmt)
  | none => none
  | some b => some (eraseB b)

def eraseB : List Stmt → List Stmt
  | [] => []
  | s :: ss => eraseS s :: eraseB ss
end

/-! ## The check -/

mutual
/-- The tree `r` is the expression `e` (no ownership annotations) with Rust's
decorations on. -/
def chkE : RExpr → Expr → Bool
  | .clone r, e | .borrow r, e | .deref r, e | .parenDeref r, e | .recCall _ r, e => chkE r e
  | .var x _, .var y => x == y
  | .lit l _ _, .lit m => litEq l m
  | .call f _ as, .call g bs => f == g && chkEs as bs
  | .prim op _ as, .prim op' bs => decide (op = op') && chkEs as bs
  | .field r f _, .field e g => f == g && chkE r e
  | .construct t c _ _ fs, .construct t' c' as => t == t' && c == c' && chkFs fs as
  | .apply f _ as, .apply g bs => chkE f g && chkEs as bs
  | .lam ps r b _, .lambda ps' r' b' => paramsEq ps ps' && tyEq r r' && chkB b b'
  | _, _ => false

def chkEs : List RExpr → List Expr → Bool
  | [], [] => true
  | r :: rs, e :: es => chkE r e && chkEs rs es
  | _, _ => false

def chkFs : List RField → List (String × Expr) → Bool
  | [], [] => true
  | .mk f _ _ r :: rs, (n, e) :: es => f == n && chkE r e && chkFs rs es
  | _, _ => false

def chkAssign : List RAssign → List (String × Expr) → Bool
  | [], [] => true
  | t :: ts, (n, e) :: us => t.x == n && chkE t.e e && chkAssign ts us
  | _, _ => false

/-- The statement `s` is the IR statement `st`. -/
def chkS : RStmt → Stmt → Bool
  | .let_ x _ ty m _ e, .let_ n ty' e' => !m && x == n && tyEq ty ty' && chkE e e'
  | .let_ x _ ty m _ e, .var_ n ty' e' => m && x == n && tyEq ty ty' && chkE e e'
  | .declare x _ ty _ _, .declare n ty' => x == n && tyEq ty ty'
  | .assign ts, .assign us => chkAssign ts us
  | .assignVal ts, .assign us => chkAssign ts us
  | .assignJoin _ ts, .assign us => chkAssign ts us
  | .addAssign x _ k, .assign [(n, .prim .index_add [.var m, k'])] =>
    x == n && x == m && chkE k k'
  | .if_ _ c t e, .if_ c' t' e' => chkE c c' && chkB t t' && chkB e e'
  | .loop b, .loop b' => chkB b b'
  | .continue_, .continue_ => true
  | .ret _ e, .return_ e' => chkE e e'
  | .unreachable _, .unreachable_ => true
  | .match_ _ r ty arms d, .match_ e ty' arms' d' => chkE r e && tyEq ty ty' && chkArms arms arms' && chkD d d'
  | _, _ => false

def chkArms : List RArm → List Arm → Bool
  | [], [] => true
  | .mk c bs _ _ b :: rs, .mk c' bs' b' :: es => c == c' && bs == bs' && chkB b b' && chkArms rs es
  | _, _ => false

def chkD : Option (List RStmt) → Option (List Stmt) → Bool
  | none, none => true
  | some b, some b' => chkB b b'
  | _, _ => false

def chkB : List RStmt → List Stmt → Bool
  | [], [] => true
  | s :: ss, st :: sts => chkS s st && chkB ss sts
  | _, _ => false
end

/-- The function tree `rf` is the declaration `d`, with the ownership
annotations of its body erased. -/
def chkFn (rf : RFn) (d : FnDecl) : Bool :=
  rf.name == d.name && rf.params.length == d.params.length &&
  (rf.params.zip d.params).all (fun ((a, s), (b, t)) => a == b && tyEq s t) &&
  tyEq rf.ret d.ret && chkB rf.body (eraseB d.body)

end Leanto.Backend.Rust.Ast
