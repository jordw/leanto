import Leanto.TailLoop
import Leanto.IR.Eval

/-!
# When a self tail call loop is proved (link 2)

`gen` checks that the backends' declaration of a function is the self tail
call loop of its plain declaration (`tailLoopOk`), and that the plain body
meets what the proof (Correctness/Passes/TailLoopRel.lean) needs:

* the parameters have distinct names, and no binder of the body (outside
  lambdas and nested loops) has one (`bindsOkB`): the loop's `assign` sets the
  parameter's binding;
* no statement of the body assigns a parameter, and none is a `continue`
  outside a nested loop (`stepOk`);
* every path of the loop's body ends in a `return`, a `continue`, an
  `unreachable` or a nested loop (`exits`): a body that ran off its end would
  loop in the emitted program where the plain one fails;
* a self call that passes a parameter as itself (`f(…, x, …)` for the
  parameter `x`), which the loop does not assign, comes after a read of `x` on
  every path to it (`stepOk`'s `R`): the call reads `x` in the plain program
  (`lookupVar`, which refuses an unassigned variable), the loop does not.

All of it is decided on the IR; a function that fails stays in the `passes`
bucket with the reason.
-/

namespace Leanto.IR.TailLoopCheck

open Lean (Name)

mutual
/-- The variables an expression surely reads when it evaluates (`evalExprD`):
not under the lazy second operand of `&&`/`||`, nor in a lambda. -/
def sv : Expr → List String
  | .var x => [x]
  | .lit _ => []
  | .call _ as => svL as
  | .prim op as => if op = .bool_and ∨ op = .bool_or then svHead as else svL as
  | .apply g as => sv g ++ svL as
  | .field e _ => sv e
  | .construct _ _ fs => svF fs
  | .lambda .. => []

def svL : List Expr → List String
  | [] => []
  | a :: as => sv a ++ svL as

/-- The first expression's (the one a lazy `&&`/`||` surely evaluates). -/
def svHead : List Expr → List String
  | [] => []
  | a :: _ => sv a

def svF : List (String × Expr) → List String
  | [] => []
  | (_, a) :: as => sv a ++ svF as
end

/-- What a statement reads before the next one runs. -/
def readsS : Stmt → List String
  | .let_ _ _ e | .var_ _ _ e => sv e
  | .assign ts => svF ts
  | .if_ c _ _ => sv c
  | .match_ sc _ _ _ => sv sc
  | _ => []

/-- A type on which `coerce` (Leanto/IR/Eval.lean) is the identity: the loop
assigns a parameter its argument's value, a call binds `coerce t` of it. -/
def coerceTriv : Ty → Bool
  | .list _ | .array _ | .uint _ | .sint _ => false
  | _ => true

/-- A self call's arguments: one passed as its own parameter has been read
(`R`); any other is assigned by the loop, at a type `coerce` keeps. -/
def argOk (R : List String) (x : String × Ty) (a : Expr) : Bool :=
  match a with
  | .var y => if y == x.1 then R.contains x.1 else coerceTriv x.2
  | _ => coerceTriv x.2

def argsOk (params : List (String × Ty)) (R : List String) (as : List Expr) : Bool :=
  (params.zip as).all fun (x, a) => argOk R x a

mutual
/-- The body's statements, with the variables read so far (`R`). -/
def stepOk (f : Name) (params : List (String × Ty)) (R : List String) : List Stmt → Bool
  | [] => true
  | s :: rest => stmtOk f params R s && stepOk f params (R ++ readsS s) rest

def stmtOk (f : Name) (params : List (String × Ty)) (R : List String) : Stmt → Bool
  | .return_ (.call g as) => if g == f then argsOk params R as else true
  | .if_ c t e => stepOk f params (R ++ sv c) t && stepOk f params (R ++ sv c) e
  | .match_ sc _ arms d => armsOk f params (R ++ sv sc) arms && (match d with
    | some b => stepOk f params (R ++ sv sc) b
    | none => true)
  | .continue_ => false
  | .assign ts => ts.all fun x => !(params.map Prod.fst).contains x.1
  | _ => true

def armsOk (f : Name) (params : List (String × Ty)) (R : List String) : List Arm → Bool
  | [] => true
  | .mk _ _ b :: arms => stepOk f params R b && armsOk f params R arms
end

mutual
/-- Every path ends in a statement after which the block does not go on. -/
def exits : List Stmt → Bool
  | [] => false
  | [s] => exitsS s
  | _ :: rest => exits rest

def exitsS : Stmt → Bool
  | .return_ _ | .continue_ | .unreachable_ | .loop _ => true
  | .if_ _ t e => exits t && exits e
  | .match_ _ _ arms d => exitsA arms && (match d with
    | some b => exits b
    | none => true)
  | _ => false

def exitsA : List Arm → Bool
  | [] => true
  | .mk _ _ b :: arms => exits b && exitsA arms
end

mutual
/-- No binder in `b` (outside nested loops' bodies and lambdas) has a name in `ps`. -/
def bindsOkB (ps : List String) : List Stmt → Bool
  | [] => true
  | s :: r => bindsOkS ps s && bindsOkB ps r

def bindsOkS (ps : List String) : Stmt → Bool
  | .let_ n _ _ | .var_ n _ _ | .declare n _ => !ps.contains n
  | .if_ _ t e => bindsOkB ps t && bindsOkB ps e
  | .match_ _ _ arms d => bindsOkA ps arms && (match d with
    | some b => bindsOkB ps b
    | none => true)
  | _ => true

def bindsOkA (ps : List String) : List Arm → Bool
  | [] => true
  | .mk _ bs b :: as => bs.all (fun x => !ps.contains x.2) && bindsOkB ps b && bindsOkA ps as
end

/-- The self tail call loop of `dp` (Leanto/TailLoop.lean's `tailLoop`), if
the proof's conditions hold (see the module comment); otherwise why not. The
declaration the backends print is used in its place only if it is this one
(`gen` compares the two). -/
def loopDecl (dp : FnDecl) : Except String FnDecl :=
  let ps := dp.params.map Prod.fst
  match TailLoop.block dp.name ps dp.body with
  | none => .error "its body is not a self tail call loop"
  | some B' =>
    if (selfCallsBlock dp.name dp.body).getD 0 == 0 then .error "it has no self call"
    else if ¬ ps.Nodup then .error "two parameters have the same name"
    else if bindsOkB ps dp.body = false then .error "a binder of the body has a parameter's name"
    else if stepOk dp.name dp.params [] dp.body = false then
      .error "a parameter is assigned, a `continue` is outside a loop, a self call passes a parameter it has not read, or the loop assigns a list, array or fixed-width parameter"
    else if exits B' = false then .error "a path of the body does not end in a `return`"
    else .ok { dp with body := [.loop B'] }

end Leanto.IR.TailLoopCheck

namespace Leanto.IR.TailLoopCheck

open Lean (Name)
open Leanto.IR.Eval

/-- `p` with each function of `gs` that `loopDecl` accepts replaced by its
loop (Correctness/Passes/TailLoopRel.lean: a call of the result that returns,
returns the same in `p`). -/
def withLoops (p : Program) (gs : List Name) : Program :=
  gs.foldl (init := p) fun q g =>
    match p.fns[g]? with
    | some dp =>
      if dp.name == g then
        match loopDecl dp with
        | .ok dq => { q with fns := q.fns.insert g dq, nodes := q.nodes + stmtsNodes dq.body }
        | .error _ => q
      else q
    | none => q

end Leanto.IR.TailLoopCheck
