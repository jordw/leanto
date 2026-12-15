import Leanto.IR

/-!
# Self tail calls as a loop

A function whose every call of itself is a direct tail call (`return f(as)`,
not inside a lambda, a loop or a lazy `&&`/`||`) becomes a loop: its body is
put in `loop { … }`, and each `return f(as)` becomes the simultaneous
assignment of the arguments to the parameters followed by `continue`. Nothing
else changes: a function with any other call of itself is left as it is (it
recurses on the host's stack), and so is one where a lambda captures a
parameter (in TypeScript, Python, Ruby, Java and Go a closure sees the
variable, so it would see the values of later iterations; `Lower` checks
that, and the Rust and Ruby printers make such a function a loop
themselves, `tailLoops` and `Backend/Ruby.lean`'s `tailLoopFresh`).

Proved to keep the function's meaning against the IR evaluator:
`Correctness/Passes/TailLoop.lean`.

Every function here is total (structural recursion on the syntax), so that
the proof can unfold it.
-/

namespace Leanto.IR

open Lean (Name)

mutual
/-- Self calls in `e`, not counting lambdas; `none` if one is in a lambda or
under a lazy operator. -/
def selfCallsExpr (f : Name) : Expr → Option Nat
  | .call g as => do
    let n ← selfCallsExprs f as 0
    return if g == f then n + 1 else n
  | .prim op as =>
    if (op == .bool_and || op == .bool_or) && anyLazyCall f as then none
    else selfCallsExprs f as 0
  | .apply g as => do
    let n ← selfCallsExpr f g
    selfCallsExprs f as n
  | .field e _ => selfCallsExpr f e
  | .construct _ _ as => selfCallsFields f as 0
  | .lambda _ _ b => if (selfCallsBlock f b).getD 1 > 0 then none else some 0
  | _ => some 0

/-- Whether some argument has a self call that is not `some 0`. -/
def anyLazyCall (f : Name) : List Expr → Bool
  | [] => false
  | a :: as => selfCallsExpr f a != some 0 || anyLazyCall f as

/-- The self calls of each expression of a list, added to `n`. -/
def selfCallsExprs (f : Name) : List Expr → Nat → Option Nat
  | [], n => some n
  | a :: as, n => match selfCallsExpr f a with
    | some k => selfCallsExprs f as (n + k)
    | none => none

def selfCallsFields (f : Name) : List (String × Expr) → Nat → Option Nat
  | [], n => some n
  | (_, a) :: as, n => match selfCallsExpr f a with
    | some k => selfCallsFields f as (n + k)
    | none => none

/-- Self calls in a block (any path), `none` as for expressions. -/
def selfCallsBlock (f : Name) (b : List Stmt) : Option Nat := selfCallsStmts f b 0

def selfCallsStmts (f : Name) : List Stmt → Nat → Option Nat
  | [], n => some n
  | s :: rest, n => match selfCallsStmt f s with
    | some k => selfCallsStmts f rest (n + k)
    | none => none

def selfCallsStmt (f : Name) : Stmt → Option Nat
  | .let_ _ _ e | .var_ _ _ e | .return_ e => selfCallsExpr f e
  | .assign ts => selfCallsFields f ts 0
  | .match_ s _ arms d => do
    let n ← selfCallsExpr f s
    let n ← selfCallsArms f arms n
    match d with | some b => (n + ·) <$> selfCallsBlock f b | none => pure n
  | .if_ c t e => do return (← selfCallsExpr f c) + (← selfCallsBlock f t) + (← selfCallsBlock f e)
  | .loop b => selfCallsBlock f b
  | _ => some 0

def selfCallsArms (f : Name) : List Arm → Nat → Option Nat
  | [], n => some n
  | .mk _ _ b :: arms, n => match selfCallsBlock f b with
    | some k => selfCallsArms f arms (n + k)
    | none => none
end

mutual
/-- Does `b` loop (not counting lambdas)? -/
def hasLoop : List Stmt → Bool
  | [] => false
  | s :: rest => hasLoopStmt s || hasLoop rest

def hasLoopStmt : Stmt → Bool
  | .loop _ => true
  | .if_ _ t e => hasLoop t || hasLoop e
  | .match_ _ _ arms d =>
    hasLoopArms arms || (match d with | some b => hasLoop b | none => false)
  | _ => false

def hasLoopArms : List Arm → Bool
  | [] => false
  | .mk _ _ b :: arms => hasLoop b || hasLoopArms arms
end

namespace TailLoop

/-- An expression with no call of `f` (outside lambdas, which hold none either). -/
def clean (f : Name) (e : Expr) : Bool := selfCallsExpr f e == some 0

/-- Whether the jump assigns the argument `x.2` to the parameter `x.1`: not
when it is the parameter itself. -/
def keepArg (x : String × Expr) : Bool := match x.2 with
  | .var q => q != x.1
  | _ => true

/-- What `return f(as)` becomes: the parameters `ps` assigned the arguments
(all evaluated before any is assigned), then `continue`. A parameter given
itself is left out (`keepArg`). -/
def jump (ps : List String) (as : List Expr) : List Stmt :=
  let ts := (ps.zip as).filter keepArg
  (if ts.isEmpty then [] else [Stmt.assign ts]) ++ [Stmt.continue_]

mutual
/-- `b` with each tail self call `return f(as)` replaced by `jump`; `none`
if `f` is called anywhere else. -/
def block (f : Name) (ps : List String) : List Stmt → Option (List Stmt)
  | [] => some []
  | s :: rest => do
    let a ← stmt f ps s
    let b ← block f ps rest
    pure (a ++ b)

def stmt (f : Name) (ps : List String) : Stmt → Option (List Stmt)
  | .return_ (.call g as) =>
    if !as.all (clean f) then none
    else if g != f then some [.return_ (.call g as)]
    else if as.length != ps.length then none
    else some (jump ps as)
  | .if_ c t e =>
    if !clean f c then none
    else do
      let t ← block f ps t
      let e ← block f ps e
      pure [.if_ c t e]
  | .match_ sc ty arms d =>
    if !clean f sc then none
    else do
      let arms ← armsOf f ps arms
      match d with
      | some b => do
        let b ← block f ps b
        pure [.match_ sc ty arms (some b)]
      | none => pure [.match_ sc ty arms none]
  | s => if selfCallsStmt f s == some 0 then some [s] else none

def armsOf (f : Name) (ps : List String) : List Arm → Option (List Arm)
  | [] => some []
  | .mk c bs b :: arms => do
    let b ← block f ps b
    let arms ← armsOf f ps arms
    pure (.mk c bs b :: arms)
end

end TailLoop

/-- The body `body` of the function `f` with parameters `ps`, as a loop, if
it calls itself, and only by direct tail calls; `none` otherwise. -/
def tailLoopBody (f : Name) (ps : List String) (body : List Stmt) : Option (List Stmt) :=
  (tailLoopInner f ps body).map fun b => [.loop b]
where
  /-- The loop's body. -/
  tailLoopInner (f : Name) (ps : List String) (body : List Stmt) : Option (List Stmt) :=
    if (selfCallsBlock f body).getD 0 == 0 then none
    else TailLoop.block f ps body

/-- `f` with `tailLoopBody`, if it applies. -/
def tailLoop (f : FnDecl) : Option FnDecl :=
  (tailLoopBody f.name (f.params.map (·.1)) f.body).map fun b => { f with body := b }

/-- `tailLoop` over every function of every module (Rust: also the functions
`Lower` left recursive because a closure captures a parameter; Rust's
closures capture a clone). -/
def tailLoops (mods : Array Module) : Array Module :=
  mods.map fun m => { m with fns := m.fns.map fun f => (tailLoop f).getD f }

end Leanto.IR
