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

/-! ## Bindings: where `Eval.coerce` acts (proved: Correctness/Target/Ruby/Check.lean)

The IR binds a value at a type (a parameter, a `let`, a `var`, a `return`) through
`Eval.coerce`: a list bound at an array type becomes an array and back, a `Nat` bound at a
fixed width is wrapped. Ruby binds the value as it is, or converts it where the tree says
(`coerce`: `Rt.as_list`, `Rt.as_array`). `bindsOk` accepts a tree only where the two agree,
for every value, and `Correctness/Target/Ruby/Check.lean` proves the Ruby semantics, which
binds as Ruby does, then gives exactly what the IR gives:

* at a binding of type `t`, either the tree converts with the function of `t`'s kind
  (`as_list` for a list, which is `coerce` on every value; `as_array` for an array, which
  is `coerce` on every value but `()`, which is `nil` like the empty list, so only of a
  value that is a sequence, `seqR`), or the value is *stable* at `t` (`coerce t v = v`,
  `stableR`);
* anywhere else a conversion is the identity (`as_list` of a value stable at a list type);
* `Γ` names the locals every value bound to which is stable at their type: a parameter,
  `let` or `var` of the same class of type (the IR's `coerce` makes the bound value
  stable), never a `match` binder, and every assignment of one assigns a stable value.

A lambda runs with an empty `Γ` (it reads what it captures as it is). -/

/-- `coerce t` depends on `t` only through this: `(1, 0)` a list, `(2, 0)` an array,
`(3, b)` `UInt b`, `(4, b)` `Int b`, `(0, 0)` any other type, which `coerce` leaves alone. -/
def tyCls : Ty → Nat × Nat
  | .list _ => (1, 0)
  | .array _ => (2, 0)
  | .uint b => (3, b)
  | .sint b => (4, b)
  | _ => (0, 0)

/-- A literal is stable at `t`: not a `Nat` bound at a fixed width. -/
def litStab (t : Ty) : Lit → Bool
  | .nat _ => (tyCls t).1 != 3 && (tyCls t).1 != 4
  | _ => true

/-- The locals of `Γ`, with the type every value bound to them is stable at. -/
abbrev TGam := List (String × Ty)

/-- The IR value of `r` (its conversions erased) is stable at `t`, whatever it is. -/
def stableR (sig : Name → Option Ty) (Γ : TGam) (t : Ty) : RExpr → Bool
  | .coerce _ _ r => stableR sig Γ t r
  | r => tyCls t == (0, 0) ||
    match r with
    | .var x _ => match Γ.lookup x with
      | some t' => tyCls t' == tyCls t
      | none => false
    | .call f _ _ => match sig f with
      | some r => tyCls r == tyCls t
      | none => false
    | .lit l _ _ => litStab t l
    | .prim .list_nil _ [] | .prim .list_drop _ [_, _] | .prim .list_range _ [_]
    | .prim .list_replicate _ [_, _] => tyCls t != (2, 0)
    | .prim .array_empty _ [] | .prim .array_push _ [_, _] => tyCls t != (1, 0)
    | .prim .list_cons _ [_, tl] => (tyCls t).1 == 3 || (tyCls t).1 == 4 || stableR sig Γ t tl
    | .prim .panic_unless _ [_, _, e] => stableR sig Γ t e
    -- a fixed-width operation gives a fixed-width value or a `Bool`, but for `to_nat`/`to_int`
    | .prim (.uint _ o) _ _ => o != "to_nat"
    | .prim (.sint _ o) _ _ => o != "to_nat" && o != "to_int"
    | _ => false

/-- The IR value of `r` is a list or an array (so not `()`, which is `nil` in Ruby). -/
def seqR : RExpr → Bool
  | .coerce _ _ r => seqR r
  | .prim .list_nil _ [] | .prim .list_cons _ [_, _] | .prim .list_drop _ [_, _]
  | .prim .list_range _ [_] | .prim .list_replicate _ [_, _] | .prim .array_empty _ []
  | .prim .array_push _ [_, _] | .prim .array_to_list _ [_] => true
  | _ => false

/-- Whether `fn` names the runtime function `name` (`Rt.name`, as the tree prints it). -/
def isConvFn (fn name : String) : Bool := fn == name || fn.endsWith ("." ++ name)

/-- The conversion `fn` (`arr`: to an array) is the IR's binding at `t`, on `r`'s value. -/
def convAt (t : Ty) (arr : Bool) (fn : String) (r : RExpr) : Bool :=
  if arr then isConvFn fn "as_array" && tyCls t == (2, 0) && seqR r
  else isConvFn fn "as_list" && tyCls t == (1, 0)

/-- The `nil?` form of `list_is_empty` (`xs.nil?`): the runtime function's branch for a value
that is not an `Array` (`list_is_empty(xs) = xs.is_a?(Array) ? xs.empty? : xs.nil?`). -/
def isNilQ : Form → Bool
  | .tmpl ps _ => ps.contains (.s ".nil?")
  | _ => false

/-- A primitive's form chosen by the kind of its operand holds of the operand: `xs.nil?` for
`list_is_empty` only of a value stable at a list type (so not an array: `Bind.lean`). -/
def primFormOk (sig : Name → Option Ty) (Γ : TGam) : Prim → Form → List RExpr → Bool
  | .list_is_empty, f, [xs] => !isNilQ f || stableR sig Γ (.list .unit) xs
  | _, _, _ => true

/-- `x` may be bound at `t`: it is not in `Γ`, or at a type of the same class. -/
def gOk (Γ : TGam) (x : String) (t : Ty) : Bool :=
  match Γ.lookup x with
  | some t' => tyCls t' == tyCls t
  | none => true

/-- A lambda's parameters (`ids` as written) and its conversions `conv` (`id = fn(id)` lines,
each of a parameter, once): a parameter of a type `coerce` leaves alone is not converted, one
of a list type is converted by `as_list`, and there is no other (an array's `as_array`, of a
value that may be `()`, is not proved). -/
def lamOk (ps : List (String × Ty)) (ids : List String) (conv : List (String × String)) : Bool :=
  ps.length == ids.length && conv.all (fun (id, _) => ids.contains id) &&
  (conv.map (·.1)).eraseDups.length == conv.length && (ps.zip ids).all fun ((_, t), id) =>
    if tyCls t == (0, 0) then (conv.lookup id).isNone
    else tyCls t == (1, 0) && match conv.lookup id with
      | some fn => isConvFn fn "as_list"
      | none => false

mutual
/-- Every conversion in `r` outside a binding is the identity, and every binding in it (a
call's arguments) is the IR's (`args`: each function's parameter types). -/
def eOk (sig : Name → Option Ty) (args : Name → Option (List Ty)) (Γ : TGam) : RExpr → Bool
  | .coerce arr fn r => !arr && isConvFn fn "as_list" && stableR sig Γ (.list .unit) r && eOk sig args Γ r
  | .var .. | .lit .. => true
  | .call f _ as => match args f with
    | some ts => ts.length == as.length && argsOk sig args Γ ts as
    | none => esOk sig args Γ as
  | .prim op f as => primFormOk sig Γ op f as && esOk sig args Γ as
  | .field r _ _ => eOk sig args Γ r
  | .construct _ _ _ fs => fsOk sig args Γ fs
  | .apply f as => eOk sig args Γ f && esOk sig args Γ as
  | .lam ps ret ids conv b => lamOk ps ids conv && sOkB sig args [] ret b

def esOk (sig : Name → Option Ty) (args : Name → Option (List Ty)) (Γ : TGam) : List RExpr → Bool
  | [] => true
  | r :: rs => eOk sig args Γ r && esOk sig args Γ rs

def fsOk (sig : Name → Option Ty) (args : Name → Option (List Ty)) (Γ : TGam) : List RField → Bool
  | [] => true
  | .mk _ _ r :: rs => eOk sig args Γ r && fsOk sig args Γ rs

def argsOk (sig : Name → Option Ty) (args : Name → Option (List Ty)) (Γ : TGam) :
    List Ty → List RExpr → Bool
  | t :: ts, .coerce arr fn r :: rs => (convAt t arr fn r && eOk sig args Γ r) && argsOk sig args Γ ts rs
  | t :: ts, r :: rs => (stableR sig Γ t r && eOk sig args Γ r) && argsOk sig args Γ ts rs
  | _, _ => true

def sOk (sig : Name → Option Ty) (args : Name → Option (List Ty)) (Γ : TGam) (ret : Ty) : RStmt → Bool
  | .local x _ ty _ (.coerce arr fn r) => gOk Γ x ty && convAt ty arr fn r && eOk sig args Γ r
  | .local x _ ty _ r => gOk Γ x ty && stableR sig Γ ty r && eOk sig args Γ r
  | .declare .. | .continue_ | .unreachable _ => true
  | .assign ts => asOk sig args Γ ts
  | .if_ c t e => eOk sig args Γ c && sOkB sig args Γ ret t && sOkB sig args Γ ret e
  | .loop _ b => sOkB sig args Γ ret b
  | .ret _ (.coerce arr fn r) => convAt ret arr fn r && eOk sig args Γ r
  | .ret _ r => stableR sig Γ ret r && eOk sig args Γ r
  | .match_ r _ arms d _ =>
    eOk sig args Γ r && armsOk sig args Γ ret arms &&
      match d with
      | some b => sOkB sig args Γ ret b
      | none => true

def asOk (sig : Name → Option Ty) (args : Name → Option (List Ty)) (Γ : TGam) : List RAssign → Bool
  | [] => true
  | .mk x _ r :: ts =>
    eOk sig args Γ r &&
      (match Γ.lookup x with
       | some t => stableR sig Γ t r
       | none => true) && asOk sig args Γ ts

def armsOk (sig : Name → Option Ty) (args : Name → Option (List Ty)) (Γ : TGam) (ret : Ty) :
    List RArm → Bool
  | [] => true
  | .mk _ bs _ _ b :: as =>
    bs.all (fun (_, l) => (Γ.lookup l).isNone) && sOkB sig args Γ ret b && armsOk sig args Γ ret as

def sOkB (sig : Name → Option Ty) (args : Name → Option (List Ty)) (Γ : TGam) (ret : Ty) :
    List RStmt → Bool
  | [] => true
  | s :: ss => sOk sig args Γ ret s && sOkB sig args Γ ret ss

end

/-- The locals of a function that `Γ` may name: its parameters and the locals its `let`s and
`var`s bind (not its lambdas'), each at the type of its first binding. -/
def bindersB : List RStmt → List (String × Ty)
  | [] => []
  | s :: ss => bindersS s ++ bindersB ss
where
  bindersS : RStmt → List (String × Ty)
    | .local x _ ty _ _ => [(x, ty)]
    | .if_ _ t e => bindersB t ++ bindersB e
    | .loop _ b => bindersB b
    | .match_ _ _ arms d _ => bindersArms arms ++ (match d with | some b => bindersB b | none => [])
    | _ => []
  bindersArms : List RArm → List (String × Ty)
    | [] => []
    | .mk _ _ _ _ b :: as => bindersB b ++ bindersArms as

/-- The names a `match` binds anywhere in a block (never in `Γ`). -/
def matchBindsB : List RStmt → List String
  | [] => []
  | s :: ss => matchBindsS s ++ matchBindsB ss
where
  matchBindsS : RStmt → List String
    | .if_ _ t e => matchBindsB t ++ matchBindsB e
    | .loop _ b => matchBindsB b
    | .match_ _ _ arms d _ => matchBindsArms arms ++ (match d with | some b => matchBindsB b | none => [])
    | _ => []
  matchBindsArms : List RArm → List String
    | [] => []
    | .mk _ bs _ _ b :: as => bs.map (·.2) ++ matchBindsB b ++ matchBindsArms as

/-- `Γ` less the locals some assignment gives a value not stable at their type. -/
def gamStep (sig : Name → Option Ty) (body : List RStmt) (Γ : TGam) : TGam :=
  Γ.filter fun (x, t) => (assignsOf body).all fun (y, r) => y != x || stableR sig Γ t r
where
  assignsOf (b : List RStmt) : List (String × RExpr) := asgB b
  asgB : List RStmt → List (String × RExpr)
    | [] => []
    | s :: ss => asgS s ++ asgB ss
  asgS : RStmt → List (String × RExpr)
    | .assign ts => ts.map fun t => (t.x, t.e)
    | .if_ _ t e => asgB t ++ asgB e
    | .loop _ b => asgB b
    | .match_ _ _ arms d _ => asgArms arms ++ (match d with | some b => asgB b | none => [])
    | _ => []
  asgArms : List RArm → List (String × RExpr)
    | [] => []
    | .mk _ _ _ _ b :: as => asgB b ++ asgArms as

def gamIter (sig : Name → Option Ty) (body : List RStmt) : Nat → TGam → TGam
  | 0, Γ => Γ
  | n + 1, Γ =>
    let Γ' := gamStep sig body Γ
    if Γ'.length == Γ.length then Γ else gamIter sig body n Γ'

/-- `Γ` for a function (any `Γ` `bindsOk` accepts is sound; this is the one the builder
and the check use): its parameters and `let`/`var` locals bound at one class of type and
never by a `match`, less those an assignment makes unstable, at the greatest fixed point. -/
def gamOf (sig : Name → Option Ty) (ps : List (String × Ty)) (body : List RStmt) : TGam :=
  let all := ps ++ bindersB body
  let mb := matchBindsB body
  let cand : TGam := (all.filter fun (x, t) =>
      !mb.contains x && all.all (fun (y, t') => y != x || tyCls t' == tyCls t)).foldl
    (fun acc (x, t) => if (acc.lookup x).isSome then acc else acc ++ [(x, t)]) []
  gamIter sig body (cand.length + 1) cand

/-- **Every binding of the tree is the IR's** (proved: `Correctness/Target/Ruby/Check.lean`):
the parameters may be in `Γ`, and the body passes `sOkB`. -/
def bindsOk (sig : Name → Option Ty) (args : Name → Option (List Ty)) (rf : RFn) : Bool :=
  let Γ := gamOf sig rf.params rf.body
  rf.params.all (fun (x, t) => gOk Γ x t) && sOkB sig args Γ rf.ret rf.body


/-! ## The builder's pass: each binding converts exactly where `bindsOk` needs it

The builder converts where the kinds it knows say (`coerceTo`); `fixBinds` then decides
each binding again with what `bindsOk` proves: a value stable at the binding's type binds
as it is, any other is converted by the type's function (`Rt.as_list`, `Rt.as_array`); a
conversion elsewhere (a constructor's field) is dropped where it is the identity (its
operand stable at its target type). Dropping or adding a conversion of a stable value
changes nothing at run time (`as_list`/`as_array` of a value already of the kind is that
value). The `nil?` form of `list_is_empty` stays only where its operand is proved a list. -/

/-- The conversions as the tree spells them, and `list_is_empty`'s runtime-call form. -/
structure ConvNames where
  asList : String
  asArray : String
  isEmptyForm : Form

/-- A tree without its outermost conversions. -/
def stripTop : RExpr → RExpr
  | .coerce _ _ e => stripTop e
  | e => e

mutual
partial def fixE (sig : Name → Option Ty) (args : Name → Option (List Ty)) (cn : ConvNames)
    (Γ : TGam) : RExpr → RExpr
  | .coerce arr fn r =>
    let r' := fixE sig args cn Γ r
    if stableR sig Γ (if arr then .array .unit else .list .unit) r' && (!arr || seqR r') then r'
    else .coerce arr fn r'
  | .call f id as =>
    match args f with
    | some ts =>
      if ts.length == as.length then .call f id ((ts.zip as).map fun (t, a) => fixBind sig args cn Γ t a)
      else .call f id (as.map (fixE sig args cn Γ))
    | none => .call f id (as.map (fixE sig args cn Γ))
  | .prim op form as =>
    let as' := as.map (fixE sig args cn Γ)
    let form' := if primFormOk sig Γ op form as' then form else cn.isEmptyForm
    .prim op form' as'
  | .field r f txt => .field (fixE sig args cn Γ r) f txt
  | .construct t c how fs =>
    .construct t c how (fs.map fun (.mk f txt r) => .mk f txt (fixE sig args cn Γ r))
  | .apply f as => .apply (fixE sig args cn Γ f) (as.map (fixE sig args cn Γ))
  | .lam ps ret ids conv b => .lam ps ret ids conv (fixB sig args cn [] ret b)
  | r => r

partial def fixBind (sig : Name → Option Ty) (args : Name → Option (List Ty)) (cn : ConvNames)
    (Γ : TGam) (t : Ty) (r : RExpr) : RExpr :=
  let core := fixE sig args cn Γ (stripTop r)
  if stableR sig Γ t core then core
  else match tyCls t with
    | (1, _) => .coerce false cn.asList core
    | (2, _) => .coerce true cn.asArray core
    | _ => core

partial def fixS (sig : Name → Option Ty) (args : Name → Option (List Ty)) (cn : ConvNames)
    (Γ : TGam) (ret : Ty) : RStmt → RStmt
  | .local x id ty m e => .local x id ty m (fixBind sig args cn Γ ty e)
  | .assign ts => .assign (ts.map fun (.mk x id e) => .mk x id (fixE sig args cn Γ e))
  | .if_ c t e => .if_ (fixE sig args cn Γ c) (fixB sig args cn Γ ret t) (fixB sig args cn Γ ret e)
  | .loop sc b => .loop sc (fixB sig args cn Γ ret b)
  | .ret imp e => .ret imp (fixBind sig args cn Γ ret e)
  | .match_ r ty arms d how =>
    .match_ (fixE sig args cn Γ r) ty
      (arms.map fun (.mk c bs pat pre b) => .mk c bs pat pre (fixB sig args cn Γ ret b))
      (d.map (fixB sig args cn Γ ret)) how
  | s => s

partial def fixB (sig : Name → Option Ty) (args : Name → Option (List Ty)) (cn : ConvNames)
    (Γ : TGam) (ret : Ty) (b : List RStmt) : List RStmt :=
  b.map (fixS sig args cn Γ ret)
end

/-- A function's tree, each binding converting exactly where `bindsOk` needs it. -/
def fixBinds (sig : Name → Option Ty) (args : Name → Option (List Ty)) (cn : ConvNames)
    (ps : List (String × Ty)) (ret : Ty) (body : List RStmt) : List RStmt :=
  fixB sig args cn (gamOf sig ps body) ret body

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
def trustOk (_sig : Name → Option Ty) (_args : Name → Option (List Ty)) (rf : RFn) (_d : FnDecl) : Bool :=
  retsB true rf.body && capturesOk rf.body

/-- The function tree `rf` is the declaration `d`. -/
def chkFn (rf : RFn) (d : FnDecl) : Bool :=
  rf.name == d.name && paramsEq rf.params d.params && tyEq rf.ret d.ret && chkB rf.body d.body

end Leanto.Backend.Ruby.Ast
