import Leanto.Frontend.HostCalls
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-! Lean terms, made simpler by steps that hold by definition: what the other passes see. -/
namespace Leanto.Frontend
open Leanto.Core
open Lean Meta Elab Command

/-- `(fun x => b) a` with a call of a host function in `a`, as `let x := a; b`: Lean computes the argument once, and
the host is called as often as Lean calls it, not once for each place `x` is used. -/
def betaLet? (e : Expr) : Option Expr :=
  match e.getAppFn, e.getAppArgs[0]? with
  | .lam n ty b _, some a =>
    if e.isApp && !a.isLambda && hasHostCall a then
      some (.letE n ty a (mkAppN b ((e.getAppArgs.extract 1 e.getAppNumArgs).map (·.liftLooseBVars 0 1))) false)
    else none
  | _, _ => none

/-- `#[]`. -/
def isEmptyArray (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOf ``Array.empty || e.isAppOf ``Array.mkEmpty || e.isAppOf ``Array.emptyWithCapacity ||
    ((e.isAppOf ``List.toArray || e.isAppOf ``Array.mk) && e.appArg!.consumeMData.isAppOf ``List.nil)

/-- `e` beta-reduced at its head, through annotations. -/
partial def norm (e : Expr) : Expr :=
  let e := e.consumeMData
  let f := e.getAppFn
  if f.isMData then norm (mkAppN f.consumeMData e.getAppArgs)
  -- a local function (`do` makes them), a condition or a slice is written where it is used
  else if e.isLet && (e.letType!.isForall || e.letType!.isSort || e.letType!.isConstOf ``String.Slice) then norm (e.letBody!.instantiate1 e.letValue!)
  -- an empty array is written where it is used: TypeScript and Python can't tell what a variable that has one is an array of
  else if e.isLet && isEmptyArray e.letValue! then norm (e.letBody!.instantiate1 e.letValue!)
  -- a `let` that its body never reads: Lean's compiler drops it (so a host's function in it is not called), and the strict settings of four
  -- of the languages refuse a variable that nothing reads
  else if e.isLet && !e.letBody!.hasLooseBVar 0 then norm (e.letBody!.lowerLooseBVars 1 1)
  else if f.isLambda && e.isApp then (match betaLet? e with | some l => l | none => norm e.headBeta) else e

/-- `e` with every non-recursive `let` of function type (not a Prop) substituted
into its body, and every application of a lambda beta-reduced, at every
depth, under binders too. Zeta and beta are definitional, so the kernel
proofs are unaffected; a let-bound function (`let f := fun …; …`, or a
partial application `let g := h x`) then reaches `view` either as the lambda
itself (when passed straight to a library function) or inlined at its call
sites. A `let` that nothing reads is dropped. A `let` of Prop type is left alone: it is a proof, not a function. -/
partial def zeta : Expr → MetaM Expr
  | .letE n ty v b d => do
    -- (from the inside out: a `let` that only one that is dropped reads is dropped too. As in `norm`)
    let b ← zeta b
    if !b.hasLooseBVar 0 then return b.lowerLooseBVars 1 1
    let v' ← zeta v
    let t ← whnf ty
    if !d && t.isForall && !(← isProp ty) then zeta (b.instantiate1 v')
    else if !d && (t.isSort || ty.isConstOf ``String.Slice) then zeta (b.instantiate1 v')
    else return .letE n (← zeta ty) v' b d
  | .app f a => do
    let e := Expr.app (← zeta f) (← zeta a)
    if e.getAppFn.isLambda then (match betaLet? e with | some l => zeta l | none => zeta e.headBeta) else return e
  | .lam n ty b bi => return .lam n (← zeta ty) (← zeta b) bi
  | .forallE n ty b bi => return .forallE n (← zeta ty) (← zeta b) bi
  | .proj t i s => return .proj t i (← zeta s)
  | .mdata _ s => zeta s
  | e => return e

/-- A type without `Id`, which `do` leaves around it. -/
partial def noId (t : Expr) : Expr := t.replace fun
  | .app (.const ``Id _) a => some (noId a)
  | _ => none

/-- From `p : m b` and `h : a = b`, `m a`. The kernel checks it. -/
def transport (ty a b motive h p : Expr) : MetaM Expr := do
  let u ← getLevel ty
  let hh := mkAppN (mkConst ``congrArg [u, .succ .zero]) #[ty, mkSort .zero, a, b, motive, h]
  return mkAppN (mkConst ``Eq.mpr [.zero]) #[motive.beta #[a], motive.beta #[b], hh, p]

end Leanto.Frontend
