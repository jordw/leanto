import Leanto.Backend.RubyAst
import Leanto.Backend.RustCheck

/-!
# The checker that accepts a Ruby AST for an IR function

The Ruby backend builds its tree with unproved code (`Ruby.bBlock`, which reads
types, the kinds of sequences and how a `match` is written) and this file is the
small part that is proved: `chkFn` compares the finished tree with the IR it
claims to implement, node by node, and says yes only when they are the same
program up to what Ruby adds (a conversion of a sequence where a value is bound,
spelling, an implicit `return`, how a loop and a `match` are written).
`Correctness/Target/Ruby/Check.lean` proves that when it says yes, the tree
evaluates (`Correctness/Target/Ruby/Sem.lean`) exactly as the IR does, in every
state. Java's checker (Leanto/Backend/JavaCheck.lean) is the template.

Three more checks are decidable and are not used by the proofs: they are what
the semantics' model of Ruby assumes of a tree (`trustOk`), so that the model is
faithful to what the printed text does.

* **Kinds** (`kindsOk`). The IR turns a list into an array, and back, where a value
  is bound at a type (`Eval.coerce`: a parameter, a `let`, a `var`, a `return`).
  Ruby does not: the tree converts (`coerce`) where the kind of the value is not
  known to be the type's, and binds it as it is where it is (`kindE`, over the
  locals whose kind their type says, `gammaOf`). The semantics converts at every
  binding, as the IR does, which is what Ruby does exactly when these hold.
  A constructor's field is not converted by the IR, so a `coerce` there is refused.
* **Returns** (`retsOk`). A `return` written as the value of the body (`ret true`)
  only where the body ends.
* **Closures** (`capturesOk`). A Ruby lambda or block sees the variables it reads
  as they are when it runs; the IR's closure copies them when it is made. They
  agree when no lambda reads a local the function assigns, and a lambda made in
  a `while true` loop reads none of the loop's own locals (each iteration of
  `loop do` has its own).
-/

namespace Leanto.Backend.Ruby.Ast

open Leanto.IR
open Lean (Name)
open Leanto.Backend.Rust.Ast (tyEq litEq paramsEq)

mutual
/-- The tree `r` is the expression `e`, with Ruby's decorations on. -/
def chkE : RExpr → Expr → Bool
  | .coerce _ _ r, e => chkE r e
  | .var x _, .var y => x == y
  | .lit l _ _, .lit m => litEq l m
  | .call f _ as, .call g bs => f == g && chkEs as bs
  | .prim op _ as, .prim op' bs => decide (op = op') && chkEs as bs
  | .field r f _, .field e g => f == g && chkE r e
  | .construct t c _ fs, .construct t' c' as => t == t' && c == c' && chkFs fs as
  | .apply f as, .apply g bs => chkE f g && chkEs as bs
  | .lam ps r _ _ b, .lambda ps' r' b' => paramsEq ps ps' && tyEq r r' && chkB b b'
  | _, _ => false

def chkEs : List RExpr → List Expr → Bool
  | [], [] => true
  | r :: rs, e :: es => chkE r e && chkEs rs es
  | _, _ => false

def chkFs : List RField → List (String × Expr) → Bool
  | [], [] => true
  | .mk f _ r :: rs, (n, e) :: es => f == n && chkE r e && chkFs rs es
  | _, _ => false

def chkAssign : List RAssign → List (String × Expr) → Bool
  | [], [] => true
  | t :: ts, (n, e) :: us => t.x == n && chkE t.e e && chkAssign ts us
  | _, _ => false

/-- The statement `s` is the IR statement `st`. -/
def chkS : RStmt → Stmt → Bool
  | .local x _ ty m e, .let_ n ty' e' => !m && x == n && tyEq ty ty' && chkE e e'
  | .local x _ ty m e, .var_ n ty' e' => m && x == n && tyEq ty ty' && chkE e e'
  | .declare x ty, .declare n ty' => x == n && tyEq ty ty'
  | .assign ts, .assign us => chkAssign ts us
  | .if_ c t e, .if_ c' t' e' => chkE c c' && chkB t t' && chkB e e'
  | .loop _ b, .loop b' => chkB b b'
  | .continue_, .continue_ => true
  | .ret _ e, .return_ e' => chkE e e'
  | .unreachable _, .unreachable_ => true
  | .match_ r ty arms d _, .match_ e ty' arms' d' => chkE r e && tyEq ty ty' && chkArms arms arms' && chkD d d'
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

/-! ## Kinds: where a sequence is bound

`tyKind t`: an `Array` type is `some true`, a `List` type `some false`, any other
`none` (the IR's `coerce` leaves those values alone). `kindE` is what the builder and
this check know of the kind of an expression's value: a local of `Γ` (bound at its
type, never assigned a value of the other kind), a call (the callee's `return` binds at
its result type), and the primitives whose result's kind is fixed or is their tail's. -/

def tyKind : Ty → Option Bool
  | .array _ => some true
  | .list _ => some false
  | _ => none

/-- The kinds of the locals whose type says their kind (`gammaOf`). -/
abbrev Gam := List (String × Bool)

def kindE (sig : Name → Option Ty) (Γ : Gam) : Expr → Option Bool
  | .var x => Γ.lookup x
  | .call f _ => (sig f).bind tyKind
  | .prim .list_nil [] => some false
  | .prim .list_cons [_, t] => kindE sig Γ t
  -- (the IR's `list_drop` gives a list; generated code keeps an array's kind, so only a
  -- list's is claimed)
  | .prim .list_drop [xs, _] => if kindE sig Γ xs == some false then some false else none
  | .prim .array_empty [] => some true
  | .prim .array_push [_, _] => some true
  -- (`array_set` gives an array in the IR and in the runtime, which turns a list into one;
  -- so does `array_set_owned`, the ownership pass's form of it)
  | .prim .array_set [_, _, _] => some true
  | .prim .array_set_owned [_, _, _] => some true
  | .prim .array_own [t] => kindE sig Γ t
  | .prim .panic_unless [_, _, e] => kindE sig Γ e
  | _ => none

mutual
/-- The locals a block binds at a list or array type, with their kinds (`let`, `var`,
`declare`; not a lambda's: a lambda's body runs as its own IR), and the tail a `match`
on a list local of `Γ0` binds. -/
def bindsB (Γ0 : Gam) : List Stmt → List (String × Option Bool)
  | [] => []
  | s :: ss => bindsS Γ0 s ++ bindsB Γ0 ss

def bindsS (Γ0 : Gam) : Stmt → List (String × Option Bool)
  | .let_ n t _ | .var_ n t _ | .declare n t => [(n, tyKind t)]
  | .if_ _ t e => bindsB Γ0 t ++ bindsB Γ0 e
  | .loop b => bindsB Γ0 b
  | .match_ sc t arms d =>
    let tail : String → Option Bool := fun f =>
      match sc, t with
      | .var x, .list _ => if f == "tail" && Γ0.lookup x == some false then some false else none
      | _, _ => none
    bindsArms Γ0 tail arms ++ (match d with | some b => bindsB Γ0 b | none => [])
  | _ => []

def bindsArms (Γ0 : Gam) (tail : String → Option Bool) : List Arm → List (String × Option Bool)
  | [] => []
  | .mk c bs b :: as =>
    bs.map (fun (f, l) => (l, if c == "cons" then tail f else none)) ++ bindsB Γ0 b ++ bindsArms Γ0 tail as
end

mutual
/-- Every assignment of a block (not a lambda's). -/
def assignsB : List Stmt → List (String × Expr)
  | [] => []
  | s :: ss => assignsS s ++ assignsB ss

def assignsS : Stmt → List (String × Expr)
  | .assign ts => ts
  | .if_ _ t e => assignsB t ++ assignsB e
  | .loop b => assignsB b
  | .match_ _ _ arms d => assignsArms arms ++ (match d with | some b => assignsB b | none => [])
  | _ => []

def assignsArms : List Arm → List (String × Expr)
  | [] => []
  | .mk _ _ b :: as => assignsB b ++ assignsArms as
end

/-- One step of `gammaOf`: the locals of `Γ` that every binding binds at one kind, and
every assignment assigns a value of that kind. -/
def gammaStep (sig : Name → Option Ty) (binds : List (String × Option Bool))
    (asg : List (String × Expr)) (Γ : Gam) : Gam :=
  Γ.filter fun (x, k) =>
    binds.all (fun (y, k') => y != x || k' == some k) &&
    asg.all (fun (y, e) => y != x || kindE sig Γ e == some k)

def gammaIter (sig : Name → Option Ty) (binds : List (String × Option Bool))
    (asg : List (String × Expr)) : Nat → Gam → Gam
  | 0, Γ => Γ
  | n + 1, Γ =>
    let Γ' := gammaStep sig binds asg Γ
    if Γ'.length == Γ.length then Γ else gammaIter sig binds asg n Γ'

/-- The locals of `d` whose kind their type says (the parameters and the locals bound at a
list or array type, less the ones a binding or an assignment gives another kind or an
unknown one), at the greatest fixed point. -/
def gammaOf (sig : Name → Option Ty) (d : FnDecl) : Gam :=
  let ps := d.params.map fun (n, t) => (n, tyKind t)
  let cand0 : Gam := (ps.filterMap fun (n, k) => k.map (n, ·))
  let pre := gammaIter sig ps [] 1 cand0
  let binds := ps ++ bindsB pre d.body
  let cand : Gam := (binds.filterMap fun (n, k) => k.map (n, ·)).eraseDups
  let asg := assignsB d.body
  gammaIter sig binds asg (cand.length + 1) cand

mutual
/-- Each binding at a list or array type converts, or binds a value of the kind, and
no `coerce` is anywhere else (`want`: the kind of the binding the expression is at). -/
def kindsE (sig : Name → Option Ty) (args : Name → Option (List Ty)) (Γ : Gam) (want : Option Bool) :
    RExpr → Expr → Bool
  | .coerce k _ r, e => want == some k && kindsE sig args Γ none r e
  | r, e =>
    (want.isNone || kindE sig Γ e == want) &&
    match r, e with
    | .call _ _ as, .call f bs =>
      match args f with
      | some ts => ts.length == as.length && kindsArgs sig args Γ ts as bs
      | none => kindsEs sig args Γ as bs
    | .prim _ _ as, .prim _ bs => kindsEs sig args Γ as bs
    | .field r _ _, .field e _ => kindsE sig args Γ none r e
    | .construct _ _ _ fs, .construct _ _ as => kindsFs sig args Γ fs as
    | .apply f as, .apply g bs => kindsE sig args Γ none f g && kindsEs sig args Γ as bs
    | _, _ => true

def kindsEs (sig : Name → Option Ty) (args : Name → Option (List Ty)) (Γ : Gam) :
    List RExpr → List Expr → Bool
  | r :: rs, e :: es => kindsE sig args Γ none r e && kindsEs sig args Γ rs es
  | _, _ => true

def kindsArgs (sig : Name → Option Ty) (args : Name → Option (List Ty)) (Γ : Gam) :
    List Ty → List RExpr → List Expr → Bool
  | t :: ts, r :: rs, e :: es => kindsE sig args Γ (tyKind t) r e && kindsArgs sig args Γ ts rs es
  | _, _, _ => true

def kindsFs (sig : Name → Option Ty) (args : Name → Option (List Ty)) (Γ : Gam) :
    List RField → List (String × Expr) → Bool
  | .mk _ _ r :: rs, (_, e) :: es => kindsE sig args Γ none r e && kindsFs sig args Γ rs es
  | _, _ => true

def kindsS (sig : Name → Option Ty) (args : Name → Option (List Ty)) (Γ : Gam) (ret : Ty) :
    RStmt → Stmt → Bool
  | .local _ _ ty _ r, .let_ _ _ e | .local _ _ ty _ r, .var_ _ _ e => kindsE sig args Γ (tyKind ty) r e
  | .assign ts, .assign us => kindsAs sig args Γ ts us
  | .if_ c t e, .if_ c' t' e' => kindsE sig args Γ none c c' && kindsB sig args Γ ret t t' && kindsB sig args Γ ret e e'
  | .loop _ b, .loop b' => kindsB sig args Γ ret b b'
  | .ret _ r, .return_ e => kindsE sig args Γ (tyKind ret) r e
  | .match_ r _ arms d _, .match_ e _ arms' d' =>
    kindsE sig args Γ none r e && kindsArms sig args Γ ret arms arms' &&
      match d, d' with
      | some b, some b' => kindsB sig args Γ ret b b'
      | _, _ => true
  | _, _ => true

def kindsAs (sig : Name → Option Ty) (args : Name → Option (List Ty)) (Γ : Gam) :
    List RAssign → List (String × Expr) → Bool
  | .mk _ _ r :: ts, (_, e) :: us => kindsE sig args Γ none r e && kindsAs sig args Γ ts us
  | _, _ => true

def kindsArms (sig : Name → Option Ty) (args : Name → Option (List Ty)) (Γ : Gam) (ret : Ty) :
    List RArm → List Arm → Bool
  | .mk _ _ _ _ b :: rs, .mk _ _ b' :: es => kindsB sig args Γ ret b b' && kindsArms sig args Γ ret rs es
  | _, _ => true

def kindsB (sig : Name → Option Ty) (args : Name → Option (List Ty)) (Γ : Gam) (ret : Ty) :
    List RStmt → List Stmt → Bool
  | s :: ss, st :: sts => kindsS sig args Γ ret s st && kindsB sig args Γ ret ss sts
  | _, _ => true
end

/-! ## Returns and closures -/

mutual
/-- `tail`: the statement ends the body (an implicit `return` is right only there). -/
def retsS (tail : Bool) : RStmt → Bool
  | .ret imp _ => !imp || tail
  | .if_ _ t e => retsB tail t && retsB tail e
  | .loop _ b => retsB false b
  | .match_ _ _ arms d _ => retsArms tail arms && (match d with | some b => retsB tail b | none => true)
  | _ => true

def retsArms (tail : Bool) : List RArm → Bool
  | [] => true
  | .mk _ _ _ _ b :: as => retsB tail b && retsArms tail as

def retsB (tail : Bool) : List RStmt → Bool
  | [] => true
  | [s] => retsS tail s
  | s :: ss => retsS false s && retsB tail ss
end

mutual
/-- The locals the expressions of a tree read inside a lambda. -/
def lamReadsE : RExpr → List String
  | .coerce _ _ r | .field r _ _ => lamReadsE r
  | .call _ _ as | .prim _ _ as => lamReadsEs as
  | .construct _ _ _ fs => lamReadsFs fs
  | .apply f as => lamReadsE f ++ lamReadsEs as
  | .lam _ _ _ _ b => readsB b
  | .var .. | .lit .. => []

def lamReadsEs : List RExpr → List String
  | [] => []
  | r :: rs => lamReadsE r ++ lamReadsEs rs

def lamReadsFs : List RField → List String
  | [] => []
  | .mk _ _ r :: rs => lamReadsE r ++ lamReadsFs rs

/-- Every local a tree reads (inside a lambda: the lambda's whole body). -/
def readsE : RExpr → List String
  | .var x _ => [x]
  | .coerce _ _ r | .field r _ _ => readsE r
  | .call _ _ as | .prim _ _ as => readsEs as
  | .construct _ _ _ fs => readsFs fs
  | .apply f as => readsE f ++ readsEs as
  | .lam _ _ _ _ b => readsB b
  | .lit .. => []

def readsEs : List RExpr → List String
  | [] => []
  | r :: rs => readsE r ++ readsEs rs

def readsFs : List RField → List String
  | [] => []
  | .mk _ _ r :: rs => readsE r ++ readsFs rs

def readsS : RStmt → List String
  | .local _ _ _ _ e | .ret _ e => readsE e
  | .assign ts => readsAs ts
  | .if_ c t e => readsE c ++ readsB t ++ readsB e
  | .loop _ b => readsB b
  | .match_ r _ arms d _ => readsE r ++ readsArms arms ++ (match d with | some b => readsB b | none => [])
  | _ => []

def readsAs : List RAssign → List String
  | [] => []
  | .mk _ _ e :: ts => readsE e ++ readsAs ts

def readsArms : List RArm → List String
  | [] => []
  | .mk _ bs _ _ b :: as => bs.map (·.2) ++ readsB b ++ readsArms as

def readsB : List RStmt → List String
  | [] => []
  | s :: ss => readsS s ++ readsB ss
end

mutual
/-- What the lambdas of a block read (not the block's own reads). -/
def lamsS : RStmt → List String
  | .local _ _ _ _ e | .ret _ e => lamReadsE e
  | .assign ts => lamsAs ts
  | .if_ c t e => lamReadsE c ++ lamsB t ++ lamsB e
  | .loop _ b => lamsB b
  | .match_ r _ arms d _ => lamReadsE r ++ lamsArms arms ++ (match d with | some b => lamsB b | none => [])
  | _ => []

def lamsAs : List RAssign → List String
  | [] => []
  | .mk _ _ e :: ts => lamReadsE e ++ lamsAs ts

def lamsArms : List RArm → List String
  | [] => []
  | .mk _ _ _ _ b :: as => lamsB b ++ lamsArms as

def lamsB : List RStmt → List String
  | [] => []
  | s :: ss => lamsS s ++ lamsB ss

/-- The locals a block binds itself (not inside a nested loop's body). -/
def ownLocalsB : List RStmt → List String
  | [] => []
  | s :: ss => ownLocalsS s ++ ownLocalsB ss

def ownLocalsS : RStmt → List String
  | .local x .. | .declare x _ => [x]
  | .if_ _ t e => ownLocalsB t ++ ownLocalsB e
  | .match_ _ _ arms d _ => ownLocalsArms arms ++ (match d with | some b => ownLocalsB b | none => [])
  | _ => []

def ownLocalsArms : List RArm → List String
  | [] => []
  | .mk _ bs _ _ b :: as => bs.map (·.2) ++ ownLocalsB b ++ ownLocalsArms as

/-- Every `while true` loop's lambdas read none of the loop's own locals. -/
def loopsOkS : RStmt → Bool
  | .loop fresh b => (fresh || (lamsB b).all (!(ownLocalsB b).contains ·)) && loopsOkB b
  | .if_ _ t e => loopsOkB t && loopsOkB e
  | .match_ _ _ arms d _ => loopsOkArms arms && (match d with | some b => loopsOkB b | none => true)
  | _ => true

def loopsOkArms : List RArm → Bool
  | [] => true
  | .mk _ _ _ _ b :: as => loopsOkB b && loopsOkArms as

def loopsOkB : List RStmt → Bool
  | [] => true
  | s :: ss => loopsOkS s && loopsOkB ss
end

mutual
/-- The locals a tree assigns (inside lambdas too). -/
def assignedE : RExpr → List String
  | .coerce _ _ r | .field r _ _ => assignedE r
  | .call _ _ as | .prim _ _ as => assignedEs as
  | .construct _ _ _ fs => assignedFs fs
  | .apply f as => assignedE f ++ assignedEs as
  | .lam _ _ _ _ b => assignedB b
  | .var .. | .lit .. => []

def assignedEs : List RExpr → List String
  | [] => []
  | r :: rs => assignedE r ++ assignedEs rs

def assignedFs : List RField → List String
  | [] => []
  | .mk _ _ r :: rs => assignedE r ++ assignedFs rs

def assignedS : RStmt → List String
  | .local _ _ _ _ e | .ret _ e => assignedE e
  | .assign ts => ts.map (·.x) ++ assignedAs ts
  | .if_ c t e => assignedE c ++ assignedB t ++ assignedB e
  | .loop _ b => assignedB b
  | .match_ r _ arms d _ => assignedE r ++ assignedArms arms ++ (match d with | some b => assignedB b | none => [])
  | _ => []

def assignedAs : List RAssign → List String
  | [] => []
  | .mk _ _ e :: ts => assignedE e ++ assignedAs ts

def assignedArms : List RArm → List String
  | [] => []
  | .mk _ _ _ _ b :: as => assignedB b ++ assignedArms as

def assignedB : List RStmt → List String
  | [] => []
  | s :: ss => assignedS s ++ assignedB ss
end

/-- No lambda reads a local the function assigns, and `loopsOkB`. -/
def capturesOk (b : List RStmt) : Bool :=
  let asg := assignedB b
  (lamsB b).all (!asg.contains ·) && loopsOkB b

/-- What the model of Ruby assumes of the tree of `d` (see the header): its kinds,
returns and closures. `sig`/`args`: each function's result and parameter types. -/
def trustOk (sig : Name → Option Ty) (args : Name → Option (List Ty)) (rf : RFn) (d : FnDecl) : Bool :=
  kindsB sig args (gammaOf sig d) d.ret rf.body d.body && retsB true rf.body && capturesOk rf.body

/-- The function tree `rf` is the declaration `d`. -/
def chkFn (rf : RFn) (d : FnDecl) : Bool :=
  rf.name == d.name && paramsEq rf.params d.params && tyEq rf.ret d.ret && chkB rf.body d.body

end Leanto.Backend.Ruby.Ast
