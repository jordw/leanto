import Leanto.Frontend.View
import Leanto.Frontend.State
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-! What a function is called with: which arguments are known, and so are no arguments of the code (`split`), and which functions can be. -/
namespace Leanto.Frontend
open Leanto.Core
open Lean Meta Elab Command

/-- The static part of a call's arguments, the free variables it captures, and the rest. -/
def split (args : Array Expr) : MetaM (Array (Option Expr) × Array Expr × Array Expr) := do
  let mut st := #[]; let mut dyn := #[]; let mut caps := #[]
  for a in args do
    if a.isApp && a.getAppFn.isFVar && (← whnf (← inferType a)).isForall && !(← isProp (← inferType a)) then
      let g ← a.getAppFn.fvarId!.getUserName
      throwError "`{g}` is a function passed in as a parameter, and `{a}` applies it to only some of its arguments: a callback may only be called on all of its arguments"
    if ← isStatic a then
      st := st.push (some a)
      for x in (collectFVars {} (← instantiateMVars a)).fvarIds do
        let x := mkFVar x
        unless caps.contains x || (← isStatic x) do caps := caps.push x
    else st := st.push none; dyn := dyn.push a
  return (st, caps, dyn)

def fill (st : Array (Option Expr)) (dyn : Array Expr) : Array Expr := Id.run do
  let mut i := 0; let mut out := #[]
  for a in st do
    match a with
    | some a => out := out.push a
    | none => out := out.push dyn[i]!; i := i + 1
  return out

def sameStatic (a b : Array (Option Expr)) : MetaM Bool := do
  unless a.size == b.size do return false
  for x in a, y in b do
    match x, y with
    | some x, some y => unless ← isDefEq x y do return false
    | none, none => pure ()
    | _, _ => return false
  return true

/-- A variable, or a field of one: what a `match` in an expression can be on. -/
def path : E → Bool | .var _ => true | .field _ _ e => path e | _ => false

/-- Code that the targets write as statements: it can't be an argument in place. -/
partial def big (forms : Bool) : E → Bool
  | .let_ .. => true
  | .case l s arms => arms.length > 2 || (l != "Bool" && !path s) || big forms s || (arms.any fun (_, b) => big forms b || (b matches .case ..)) ||
    -- with a constant on one side it is `&&` or `||`
    (!forms && !(arms.any fun (_, b) => (b matches .con "Bool" _ _)))
  | _ => false

/-- The names of a function's, or a constructor's, last `n` arguments. -/
def argNames (c : Name) (n : Nat) : MetaM (List Name) := do
  forallTelescope (← inferType (← mkConstWithFreshMVarLevels c)) fun xs _ => do
    return (← xs.toList.mapM (·.fvarId!.getUserName)).drop (xs.size - n)

/-- A declaration translation may reach but need not be public across a
model boundary: constructors, projections, instances and generated
matchers/recursors are machinery, not a model's operations. -/
def modelMachinery (env : Environment) (f : Name) : MetaM Bool := do
  if (← getProjectionFnInfo? f).isSome then return true
  match env.find? f with
  | some (.ctorInfo _) => return true
  | some (.recInfo _) => return true
  | _ =>
    -- by what Lean records about the declaration, never by its spelling: a
    -- helper named `installFee` is an operation, not an instance
    return (← isInstance f) || (← isMatcher f) || isAuxRecursor env f ||
      isNoConfusion env f || f.hasMacroScopes || f.isInternalDetail

/-- The arguments that `f` is given by its calls of itself. -/
partial def ownCalls (f : String) : E → List (List E)
  | .call g ts => (if g == f then [ts] else []) ++ ts.flatMap (ownCalls f)
  | .let_ _ a b => ownCalls f a ++ ownCalls f b
  | .con _ _ ts | .prim _ ts => ts.flatMap (ownCalls f)
  | .host g ts => ownCalls f g ++ ts.flatMap (ownCalls f)
  | .case _ s arms => ownCalls f s ++ arms.flatMap fun (_, b) => ownCalls f b
  | .field _ _ s => ownCalls f s
  | _ => []

/-- The arguments `ys` of a recursive function that say how deep it goes: the one that Lean's own recursion is on, or else those
that each of its calls of itself changes. `app`: the call with those arguments, `g`: its name. -/
def deepIn (f : Name) (app : Expr) (ys : Array Expr) (g : String) (params : List String) (code : E) : MetaM (List Nat) := do
  let on := (Elab.Structural.eqnInfoExt.find? (← getEnv) f).bind fun i => app.getAppArgs[i.recArgPos]?.bind (ys.idxOf? ·)
  if let some i := on then return [i]
  let calls := ownCalls g code
  return (List.range ys.size).filter fun i => calls.all fun ts => match ts[i]?, params[i]? with
    | some (.var x), some p => x != p
    | _, _ => true

/-- A type of a user's own with fields of its own type. -/
def ownRecursive (t : Expr) : MetaM Bool := do
  let some c := (← whnf t).getAppFn.constName? | return false
  let env ← getEnv
  if [`Init, `Std, `Lean, `Leanto].contains (((env.getModuleIdxFor? c).bind fun i => env.header.moduleNames[i.toNat]?).getD .anonymous).getRoot then return false
  return env.find? c matches some (.inductInfo { isRec := true, .. })

/-- A call to `g` somewhere not in tail position (root, let-body and
case arms are tail positions; arguments are not). -/
partial def nonTailCall (g : String) : E → Bool → Bool
  | .call f args, tail => (f == g && !tail) || args.any (nonTailCall g · false)
  | .let_ _ e b, tail => nonTailCall g e false || nonTailCall g b tail
  | .case _ e arms, _ => nonTailCall g e false || arms.any (fun (_, b) => nonTailCall g b true)
  | .con _ _ args, _ => args.any (nonTailCall g · false)
  | .field _ _ e, _ => nonTailCall g e false
  | .prim _ args, _ => args.any (nonTailCall g · false)
  | _, _ => false

/-- The type of `a` is a function type: a Pi type that is not a Prop. -/
partial def funTy (a : Expr) : MetaM Bool := do
  let t ← whnf (← inferType a)
  return t.isForall && !(← isProp t)

/-- A function argument that can be specialised to: a definition, whole or
partly applied (constructors and projections included), a lambda, or a field
access (refused in the body when the record is only a variable). A variable,
a choice, or a match that picks the function is not known. -/
partial def knownFun? (a : Expr) : MetaM Bool := do
  let a := norm (← zeta a)
  let h := a.getAppFn
  if h.isLambda then return true
  if h.isConst then
    let c := h.constName!
    return !(c == ``ite || c == ``dite || isCasesOnRecursor (← getEnv) c)
  return a.isProj

/-- The names in a known function, for a specialisation's copy name: its head
definition, a lambda's marker, and the definitions and literals inside it. -/
partial def funParts : Expr → List String
  | .app a b => funParts a ++ funParts b
  | .lam _ _ b _ => "lambda" :: funParts b
  | .letE _ _ v b _ => funParts v ++ funParts b
  | .proj _ _ s => funParts s
  | .mdata _ s => funParts s
  | .const c _ => [clean c]
  | .lit (.natVal n) => [toString n]
  | .lit (.strVal s) => [clean (Name.mkSimple s)]
  | _ => []

/-- `s` occurs in `e`. -/
partial def containsSub (s : Expr) : Expr → Bool
  | e => if e == s then true else match e with
    | .app a b => containsSub s a || containsSub s b
    | .lam _ t b _ => containsSub s t || containsSub s b
    | .letE _ t v b _ => containsSub s t || containsSub s v || containsSub s b
    | .proj _ _ x => containsSub s x
    | .mdata _ x => containsSub s x
    | _ => false

end Leanto.Frontend
