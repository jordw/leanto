import Lean
import Leanto.Attr
import Leanto.Core.Strings
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-! How often a definition calls a function that the host passes in: a definition whose code would call it more often than Lean does is refused. -/
namespace Leanto.Frontend
open Leanto.Core
open Lean Meta Elab Command

/-- A call of a function the host passed in occurs in `e`. -/
def hasHostCall (e : Expr) : Bool := (e.find? fun s => s.isApp && s.getAppFn.isFVar).isSome

/-- Whether `decide p`, with `inst` to decide it, makes the host calls that `p` shows, each once: `inst` is put together from Lean's own
instances as `p` is (or is that of `x = y` that `deriving DecidableEq` makes, given the two sides), and all that is around a call in `p` is
a comparison, a connective, arithmetic or a constructor, which the generated code computes once and in Lean's order. Not a pair, of which
Lean makes every call before it compares; nor `≤` of strings, `min` and `max`, which are generated with the sides turned or written twice. -/
partial def decidesPlainly (p inst : Expr) (calls : List Expr) : MetaM Bool := do
  let env ← getEnv
  let lean (c : Name) : Bool := ((env.getModuleIdxFor? c).bind fun k => env.header.moduleNames[k]?).any fun m =>
    [`Init, `Std, `Leanto].contains m.getRoot
  -- (a function that is only handed on can be called where it isn't seen)
  let noFunction (e : Expr) : MetaM Bool := (collectFVars {} e).fvarIds.allM fun x => return !(← whnfR (← x.getType)).isForall
  let rec plain (e : Expr) : MetaM Bool := do
    let e := e.consumeMData
    if !hasHostCall e then noFunction e
    else if e.getAppFn.isFVar then e.getAppArgs.allM plain
    else
      let some c := e.getAppFn.constName? | return false
      -- (by any name of the type; and `+` of a project's own type can compute its sides in any order)
      let ty ← match e.getAppArgs[0]? with | some t => whnfR t | none => pure e
      if [``Eq, ``Ne, ``LT.lt, ``GT.gt, ``And, ``Or, ``Not].contains c ||
          ([``HAdd.hAdd, ``HMul.hMul].contains c && (ty.isConstOf ``Nat || ty.isConstOf ``Int)) ||
          ([``LE.le, ``GE.ge].contains c && !ty.isConstOf ``String) || (env.isConstructor c && c != ``Prod.mk) then e.getAppArgs.allM plain
      else return false
  -- what `i` computes with, if it is put together so (`decidable_of_iff` can decide `p` by way of something without its calls)
  let rec own (i : Expr) : MetaM (Option (List Expr)) := do
    let i := i.consumeMData
    let some c := i.getAppFn.constName? | return none
    if env.isConstructor c || "decidable_of".isPrefixOf c.getString! then return none
    let args := i.getAppArgs
    if lean c then
      let mut parts := []
      for a in args do
        let t ← whnfR (← inferType a)
        if t.isAppOfArity ``Decidable 1 then
          let some ps ← own a | return none
          parts := parts ++ ps
        else if t.isForall then
          if !(← noFunction a) then return none
        else if !t.isProp && !(← isProp t) then parts := a :: parts
      return some parts
    else
      let t ← whnfR (← inferType i)
      let n := args.size - 2
      if t.isAppOfArity ``Decidable 1 && t.appArg!.isAppOfArity ``Eq 3 && args.size ≥ 2 &&
          args[n]! == t.appArg!.appFn!.appArg! && args[n + 1]! == t.appArg!.appArg! then
        return if ← (args.extract 0 n).allM noFunction then some [args[n]!, args[n + 1]!] else none
      else return none
  unless ← plain p do return false
  -- (`let c := a` makes `f c` and `f a` one call)
  let written ← calls.mapM fun c => zetaReduce c
  unless written.eraseDups.length == written.length do return false
  let some parts ← own inst | return false
  return calls.all fun c => parts.any (c.occurs ·)

/-- The host calls `e` may make on one path, each once, for `checkRepeatedHost`. -/
partial def hostCallsOnPath (fn : Name) (e : Expr) (once : Bool := true) : MetaM (List Expr) := do
  let e := e.consumeMData
  let repeated (c : Expr) : MetaM Unit := throwError "{fn}: the host function call `{c}` can run more than once on one path: Lean may merge equal calls into one, and then the host would be called a different number of times than in the generated code. Bind the result with `let r := {c}` and use `r`"
  -- `a` then `b` on one path: a call in both runs twice
  let seq (a b : List Expr) : MetaM (List Expr) := do
    for c in b do if a.contains c then repeated c
    return a ++ b
  let seqs (es : List (List Expr)) : MetaM (List Expr) := es.foldlM seq []
  -- one of several alternatives runs: a call in two of them runs once
  let alts (es : List (List Expr)) : List Expr := es.foldl (fun acc l => acc ++ l.filter (!acc.contains ·)) []
  match e with
  | .lam n t b bi =>
    withLocalDecl n bi t fun x => do
      let cs ← hostCallsOnPath fn (b.instantiate1 x) once
      let closed := cs.filter (!·.containsFVar x.fvarId!)
      if !once && !closed.isEmpty then
        throwError "{fn}: the host function call `{closed.head!}` is inside a function that may run many times, and does not depend on its arguments: Lean may hoist or merge it, and then the host would be called a different number of times. Bind the result with `let r := {closed.head!}` outside it and use `r`"
      return closed
  | .letE n t v b _ =>
    let cv ← hostCallsOnPath fn v once
    withLetDecl n t v fun x => do
      let cb ← hostCallsOnPath fn (b.instantiate1 x) once
      seq cv (cb.filter (!·.containsFVar x.fvarId!))
  | .proj _ _ x => hostCallsOnPath fn x once
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if f.isFVar then
      let cs ← seqs (← args.toList.mapM (hostCallsOnPath fn · false))
      seq cs [e]
    else
    -- in a `for` body a call that reads the element and no variable that the loop changes has nowhere to be bound
    if let (some ``ForIn.forIn, some body) := (f.constName?, args.back?) then
      lambdaBoundedTelescope body 2 fun xs b => do
        if let #[x, vars] := xs then
          for c in ← hostCallsOnPath fn b false do
            if c.containsFVar x.fvarId! && !c.containsFVar vars.fvarId! then
              throwError "{fn}: the host function call `{c}` is in the body of a `for` and reads none of the variables that the loop changes. Lean has the body as a function of the element and then of those variables, so it may move such a call out of the inner one, and binding it with `let` doesn't stop that. Write the loop as a fold whose function takes the element last, `xs.foldl (fun t x => t + f x) 0`, or as a recursive function of your own that passes the variables on as arguments"
    if let some m ← matchMatcherApp? e then
      let d ← seqs (← (m.discrs ++ m.remaining).toList.mapM (hostCallsOnPath fn · false))
      let a ← m.alts.toList.mapM (hostCallsOnPath fn · once)
      seq d (alts a)
    else match f.constName?, args.size with
    | some ``ite, 5 =>
      let c ← hostCallsOnPath fn args[1]! false
      seq c (alts [← hostCallsOnPath fn args[3]! once, ← hostCallsOnPath fn args[4]! once])
    | some ``dite, 5 =>
      let c ← hostCallsOnPath fn args[1]! false
      seq c (alts [← hostCallsOnPath fn args[3]! once, ← hostCallsOnPath fn args[4]! once])
    | some ``cond, 4 =>
      let c ← hostCallsOnPath fn args[1]! false
      seq c (alts [← hostCallsOnPath fn args[2]! once, ← hostCallsOnPath fn args[3]! once])
    | some c, _ =>
      -- `decide p` has `p` twice: as what is decided, and in what decides it, which is what runs
      if c == ``Decidable.decide && args.size == 2 && hasHostCall args[0]! then
        let calls ← hostCallsOnPath fn args[0]! false
        if ← decidesPlainly args[0]! args[1]! calls then return calls
      if isCasesOnRecursor (← getEnv) c || ((← getEnv).find? c).any (fun i => i matches .recInfo _) then
        if hasHostCall e then
          throwError "{fn}: a host function is called inside `{c}`, which leanto cannot check for calls that Lean may merge: bind the call's result with `let` first"
      seqs (← args.toList.mapM (hostCallsOnPath fn · false))
    | none, _ => seqs ((← hostCallsOnPath fn f false) :: (← args.toList.mapM (hostCallsOnPath fn · false)))
  | _ => return []

/-- Refuses a definition in which the same host call (the same callback on equal arguments) can run twice on one
path: Lean's compiler merges equal calls, so it would call the host once where the generated code calls it twice.
Equal calls in different branches of one `if` or `match` are fine. -/
def checkRepeatedHost (fn : Name) (rhs : Expr) : MetaM Unit := do
  if hasHostCall rhs then discard <| hostCallsOnPath fn rhs

end Leanto.Frontend
