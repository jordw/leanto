import Leanto.Frontend.Progress
import Leanto.Frontend.View
import Leanto.Frontend.State
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-! Recursive definitions as loops, before they are translated: each function here gives an equation that Lean proves, with a body whose
calls of itself come last, or nothing. -/
namespace Leanto.Frontend
open Leanto.Core
open Lean Meta Elab Command

/-- Subexpressions matching `p`, outermost first. -/
partial def collectAppsB (p : Expr → Bool) : Expr → List Expr
  | .app a b => (if p (.app a b) then [.app a b] else []) ++ collectAppsB p a ++ collectAppsB p b
  | .lam _ t b _ => collectAppsB p t ++ collectAppsB p b
  | .letE _ t v b _ => collectAppsB p t ++ collectAppsB p v ++ collectAppsB p b
  | .proj _ _ s => collectAppsB p s
  | .mdata _ s => collectAppsB p s
  | e => if p e then [e] else []

/-- Replace every occurrence of the exact subterm `from` by `to`. -/
partial def replSubB (src to : Expr) : Expr → Expr
  | e => if e == src then to
    else match e with
      | .app a b => .app (replSubB src to a) (replSubB src to b)
      | .lam n t b bi => .lam n (replSubB src to t) (replSubB src to b) bi
      | .letE n t v b d => .letE n (replSubB src to t) (replSubB src to v) (replSubB src to b) d
      | .proj t i s => .proj t i (replSubB src to s)
      | .mdata m s => .mdata m (replSubB src to s)
      | e => e

/-- Nested `Prod` of the given types (right-associated, `Unit` for []). -/
partial def prodTyB : List Expr → Expr
  | [] => mkConst ``Unit
  | [t] => t
  | t :: r => mkApp2 (mkConst ``Prod) t (prodTyB r)

/-- The `i`-th component of a packed value. -/
partial def projOfB (p : Expr) : Nat → Nat → Expr
  | 0, _ => p
  | 1, _ => p
  | _, 0 => .proj ``Prod 0 p
  | n + 2, i + 1 => projOfB (.proj ``Prod 1 p) (n + 1) i

/-- Pack values into the nested-prod shape of `prodTyB`. -/
partial def packValB : List Expr → MetaM Expr
  | [] => pure (mkConst ``Unit.unit)
  | [v] => pure v
  | v :: r => do
    let tv ← inferType v
    let trs ← r.mapM inferType
    let pv ← packValB r
    mkAppM ``Prod.mk #[tv, prodTyB trs, v, pv]

/-- For a function `f` that calls itself for the rest of the list that it makes, `x :: f rest`: the theorem `f args = f.small_onto args []`,
where `f.small_onto args acc` is what `acc` was made from, last first, and then `f args`. Its own equation (`small_eqn`) has each such call
last, so it is a loop. None if `f` calls itself in another way too, or never so. -/
partial def consLoop? (f eqn : Name) : MetaM (Option Name) := do
  let n := f.str "small_onto"
  if (← getEnv).contains (n ++ `start) then return some (n ++ `start)
  let info ← getConstInfo f
  let us := info.levelParams.map mkLevelParam
  let calls (e : Expr) : Bool := (e.find? (·.isConstOf f)).isSome
  let conses ← IO.mkRef 0
  let s ← saveState
  try
    forallTelescope (← inferType (mkConst eqn us)) fun xs t => do
      let some (β, l, r) := t.eq? | return none
      let β ← whnfR β
      unless β.isAppOf ``List && l.getAppArgs == xs && l.isAppOf f && calls r do return none
      let u := β.getAppFn.constLevels!
      let onto (acc e : Expr) : Expr := mkApp3 (mkConst ``List.reverseAux u) β.appArg! acc e
      let abort {α} : MetaM α := throwError "no such loop"
      -- `e` onto `acc`, with the calls last, and that it is that
      let rec push (acc e : Expr) : MetaM (Expr × Expr) := do
        let e := norm (← instantiateMVars e)
        unless calls e do
          let r := if e.isAppOf ``List.nil then mkApp2 (mkConst ``List.reverse u) β.appArg! acc else onto acc e
          return (r, ← mkEqRefl r)
        if e.isAppOf f && e.getAppNumArgs == xs.size then
          if e.getAppArgs.any calls then abort
          let r := mkAppN (mkConst n us) (e.getAppArgs.push acc)
          return (r, ← mkEqRefl r)
        if let .letE x ty v b _ := e then
          if calls v then abort
          return ← withLocalDeclD x ty fun y => do
            let (r, p) ← push acc (b.instantiate1 y)
            return (.letE x ty v (r.abstract #[y]) false, (← mkLambdaFVars #[y] p).beta #[v])
        match e.getAppFnArgs with
        | (``List.cons, #[α, x, t]) =>
          if calls x then abort
          conses.modify (· + 1)
          return ← push (mkApp3 (mkConst ``List.cons u) α x acc) t
        | (``HAppend.hAppend, #[_, _, _, _, a, b]) | (``List.append, #[_, a, b]) =>
          if calls a then abort
          conses.modify (· + 1)
          let (r, p) ← push (onto a acc) b
          return (r, ← mkEqTrans (← mkAppM ``Loop.onto_append #[acc, a, b]) p)
        | (``ite, #[_, c, i, a, b]) =>
          if calls c || calls i then abort
          let (a', p) ← push acc a
          let (b', q) ← push acc b
          return (← mkAppOptM ``ite #[β, c, i, a', b'], ← mkAppOptM ``Loop.onto_ite #[none, c, i, acc, a, b, a', b', p, q])
        | (``dite, #[_, c, i, a, b]) =>
          if calls c || calls i then abort
          let arm (p a : Expr) : MetaM (Expr × Expr) := withLocalDeclD `h p fun h => do
            let (r, pf) ← push acc (a.beta #[h])
            return (← mkLambdaFVars #[h] r, ← mkLambdaFVars #[h] pf)
          let (a', p) ← arm c a
          let (b', q) ← arm (mkNot c) b
          return (← mkAppOptM ``dite #[β, c, i, a', b'], ← mkAppOptM ``Loop.onto_dite #[none, c, i, acc, a, a', b, b', p, q])
        | _ => pure ()
        if let some (e', p) ← toSparse? e then
          let (r, q) ← push acc e'
          return (r, ← mkEqTrans (← mkCongrArg (mkApp2 (mkConst ``List.reverseAux u) β.appArg! acc) p) q)
        let .cases app m ctors alts ← view e | abort
        let args := app.getAppArgs
        let some (.ctorInfo cv) := (← getEnv).find? (ctors.headD .anonymous) | abort
        let .const co (_ :: vs) := app.getAppFn | abort
        if calls args[m]! || m != cv.numParams + 1 then abort
        let T ← whnfR (← inferType args[m]!)
        let motive := Expr.lam `x T β .default
        let arms ← (ctors.zip alts).mapM fun (c, alt) => do
          let some (.ctorInfo cv) := (← getEnv).find? c | abort
          forallBoundedTelescope (← inferType alt) cv.numFields fun ys _ => do
            let (r, p) ← push acc (alt.beta ys)
            return (← mkLambdaFVars ys r, ← mkLambdaFVars ys p)
        let ps := args.extract 0 cv.numParams
        let new (y : Expr) : Expr := mkAppN (mkConst co (.succ (u.headD .zero) :: vs)) (ps ++ #[motive, y] ++ (arms.map (·.1)).toArray)
        let goal ← withLocalDeclD `y T fun y => do mkLambdaFVars #[y] (← mkEq (onto acc (mkAppN app.getAppFn (args.set! m y))) (new y))
        return (new args[m]!, mkAppN (mkConst co (.zero :: vs)) (ps ++ #[goal, args[m]!] ++ (arms.map (·.2)).toArray))
      withLocalDeclD `acc β fun acc => do
        let ys := xs.push acc
        addDecl <| .defnDecl { name := n, levelParams := info.levelParams, type := ← mkForallFVars ys β, value := ← mkLambdaFVars ys (onto acc l)
                               hints := .regular 0, safety := .safe }
        let (r', p) ← push acc r
        if (← conses.get) == 0 then abort
        let here := mkAppN (mkConst n us) ys
        let pf ← mkEqTrans (← mkCongrArg (mkApp2 (mkConst ``List.reverseAux u) β.appArg! acc) (mkAppN (mkConst eqn us) xs)) p
        Kernel.addThm { name := n ++ `small_eqn, levelParams := info.levelParams, type := ← mkForallFVars ys (← mkEq here r')
                        value := ← mkLambdaFVars ys pf }
        let nil := mkApp (mkConst ``List.nil u) β.appArg!
        Kernel.addThm { name := n ++ `start, levelParams := info.levelParams
                        type := ← mkForallFVars xs (← mkEq l (mkAppN (mkConst n us) (xs.push nil))), value := ← mkLambdaFVars xs (← mkEqRefl l) }
        return some (n ++ `start)
  catch _ => s.restore; return none

/-- The body of a `for`, `r` of type `β`, with what is done after it (to go on, or to stop) at each of its ends, where it is plain which
of the two it is: no `ForInStep` is made and taken apart again at every turn. And that it is `r`. -/
partial def loopEnds (β r : Expr) : MetaM (Expr × Expr) := do
  let u ← getLevel β
  -- `f e`, for the function `f` of what the body gives (none: `e` itself, before the body), and that it is that
  let rec push (f : Option Expr) (e : Expr) : MetaM (Expr × Expr) := do
    let at_ (e : Expr) : Expr := match f with | some f => f.beta #[e] | none => e
    let stop : MetaM (Expr × Expr) := return (at_ e, ← mkEqRefl (at_ e))
    let e := norm (← instantiateMVars e)
    if let .letE x ty v b _ := e then
      return ← withLocalDeclD x ty fun y => do
        let (r, p) ← push f (b.instantiate1 y)
        return (.letE x ty v (r.abstract #[y]) false, (← mkLambdaFVars #[y] p).beta #[v])
    -- (as `pure` has it)
    let e := (← if f.isSome then toCtor? e else pure none).getD e
    if e.isAppOf ``ForInStep.done || e.isAppOf ``ForInStep.yield then
      let some f := f | return ← stop
      -- (the arms of `ForInStep.casesOn` are its last two arguments)
      let arms := (f.beta #[e]).getAppArgs
      let r := norm ((arms[arms.size - (if e.isAppOf ``ForInStep.done then 2 else 1)]!).beta #[e.appArg!])
      return (r, ← mkEqRefl r)
    match e.getAppFnArgs with
    | (``ite, #[α, c, i, a, b]) =>
      let f' := f.getD (.lam `r β (.bvar 0) .default)
      let (a', p) ← push f a
      let (b', q) ← push f b
      -- (made as they are: Lean's own check of them doesn't unfold every `match`)
      return (mkAppN (mkConst ``ite [u]) #[β, c, i, a', b'], mkAppN (mkConst ``Loop.at_ite) #[α, β, c, i, f', a, b, a', b', p, q])
    | (``dite, #[α, c, i, a, b]) =>
      let f' := f.getD (.lam `r β (.bvar 0) .default)
      let arm (p a : Expr) : MetaM (Expr × Expr) := withLocalDeclD `h p fun h => do
        let (r, pf) ← push f (a.beta #[h])
        return (← mkLambdaFVars #[h] r, ← mkLambdaFVars #[h] pf)
      let (a', p) ← arm c a
      let (b', q) ← arm (mkNot c) b
      return (mkAppN (mkConst ``dite [u]) #[β, c, i, a', b'], mkAppN (mkConst ``Loop.at_dite) #[α, β, c, i, f', a, b, a', b', p, q])
    | _ => pure ()
    if let some (e', p) ← toSparse? e then
      let (r, q) ← push f e'
      let p ← match f with | some f => mkCongrArg f p | none => pure p
      return (r, ← mkEqTrans p q)
    -- (`view` has no rule for a variable, for one)
    let .cases app m ctors alts ← (try view e catch _ => pure (.nat 0)) | return ← stop
    let args := app.getAppArgs
    let some (.ctorInfo cv) := (← getEnv).find? (ctors.headD .anonymous) | return ← stop
    let .const co (_ :: vs) := app.getAppFn | return ← stop
    if m != cv.numParams + 1 then return ← stop
    let T ← whnfR (← inferType args[m]!)
    if f.isNone && cv.induct == ``ForInStep then
      let f := Expr.lam `r T (mkAppN app.getAppFn (args.set! m (.bvar 0))) .default
      return ← push (some f) args[m]!
    let motive := Expr.lam `x T β .default
    let arms ← (ctors.zip alts).mapM fun (c, alt) => do
      let some (.ctorInfo cv) := (← getEnv).find? c | throwError "{c}"
      forallBoundedTelescope (← inferType alt) cv.numFields fun ys _ => do
        let (r, p) ← push f (alt.beta ys)
        return (← mkLambdaFVars ys r, ← mkLambdaFVars ys p)
    let ps := args.extract 0 cv.numParams
    let new (y : Expr) : Expr := mkAppN (mkConst co (u :: vs)) (ps ++ #[motive, y] ++ (arms.map (·.1)).toArray)
    let goal ← withLocalDeclD `y T fun y => do mkLambdaFVars #[y] (← mkEq (at_ (mkAppN app.getAppFn (args.set! m y))) (new y))
    return (new args[m]!, mkAppN (mkConst co (.zero :: vs)) (ps ++ #[goal, args[m]!] ++ (arms.map (·.2)).toArray))
  push none r

/-- `r` as `loopEnds` has it, and the equation `thm` (of `r`) with that. None where it can't be done: then the loop stays as it is. -/
partial def loopEnds? (xs : Array Expr) (β r thm : Expr) : MetaM (Option (Expr × Expr)) := do
  let s ← saveState
  try
    let (r, p) ← loopEnds β r
    let thm ← instantiateMVars (← mkEqTrans thm p)
    -- (Lean's own check doesn't unfold a `match` to see that it is the one that `view` gives; its kernel does)
    if let .error e := Lean.Kernel.check (← getEnv) (← getLCtx) thm then throwError e.toMessageData (← getOptions)
    return some (r, ← mkLambdaFVars xs thm)
  catch err => smallLog s!"a loop stays as it is: {← err.toMessageData.toString}"; s.restore; return none

/-- Whether nothing is left to do after `call` wherever `e` has it: such a function is a loop as it is, and one that can stop early. -/
partial def callsLast (call e : Expr) : MetaM Bool := do
  let has (e : Expr) : Bool := (e.find? (· == call)).isSome
  let e := norm e
  if e == call || !has e then return true
  if let .letE x t v b _ := e then return !has v && (← withLocalDeclD x t fun y => callsLast call (b.instantiate1 y))
  match e.getAppFnArgs with
  | (``or, #[a, b]) | (``and, #[a, b]) => return !has a && (← callsLast call b)
  | (``ite, #[_, c, i, a, b]) => return !has c && !has i && (← callsLast call a) && (← callsLast call b)
  | (``dite, #[_, c, i, a, b]) =>
    return !has c && !has i && (← [a, b].allM fun f => lambdaTelescope f fun _ b => callsLast call b)
  | _ => pure ()
  if let some (e', _) ← toSparse? e then return ← callsLast call e'
  let .cases app m _ alts ← view e | return false
  return !has app.getAppArgs[m]! && (← alts.allM fun f => lambdaTelescope f fun _ b => callsLast call b)

/-- If `f`'s equation is a foldr over its list argument (nil case, and
one cons case whose only recursive call is on the tail with every
other argument unchanged), rewrite it to `List.foldr` and return the
new right-hand side with a proof of the new equation, by
`Loop.foldr_of_eq` instantiated at this function (the two equations
are the original equation at `[]` and at `x :: xs`). -/
partial def tryFoldr (f : Name) (eqn0 : Name) (all caps ys : Array Expr) (resultTy : Expr) (rhs : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let rhsN := norm rhs
  let .cases app m ctors alts := ← view rhsN | return none
  unless ctors.length == 2 && ctors[0]! == ``List.nil && ctors[1]! == ``List.cons do return none
  let scrut := app.getAppArgs[m]!
  unless scrut.isFVar do return none
  let some li := all.toList.findIdx? (fun a => a.isFVar && a.fvarId! == scrut.fvarId!) | return none
  if li < caps.size then return none
  let listTy ← inferType scrut
  unless listTy.isAppOf ``List do return none
  let elemTy := listTy.getAppArgs[0]!
  let nilBody ← forallBoundedTelescope (← inferType alts[0]!) (0 : Nat) fun ys0 _ => pure (norm (alts[0]!.beta ys0))
  forallBoundedTelescope (← inferType alts[1]!) (2 : Nat) fun ys2 _ => do
    let xF := ys2[0]!
    let xsF := ys2[1]!
    let consBody := norm (← Core.betaReduce (alts[1]!.beta ys2))
    let selfApps := (collectAppsB (fun e => e.isApp && e.getAppFn.constName? == some f) consBody).filter (fun e => e.getAppArgs.size == all.size)
    let badSelf := (collectAppsB (fun e => e.isApp && e.getAppFn.constName? == some f) consBody).any (fun e => e.getAppArgs.size != all.size && selfApps.all (fun s => (collectAppsB (· == e) s).isEmpty))
    if badSelf || selfApps.isEmpty || selfApps.any (· != selfApps[0]!) then return none
    -- a foldr runs its step from the last element to the first, and a recursion runs it from the first: a call
    -- of a host function in the step would be made in the reverse order (and Lean's order is the recursion's)
    if hasHostCall consBody then return none
    let S := selfApps[0]!
    let sargs := S.getAppArgs
    unless sargs[li]!.isFVar && sargs[li]!.fvarId! == xsF.fvarId! do return none
    for j in [0:all.size] do
      if j != li then unless sargs[j]! == all[j]! do return none
    if ← callsLast S consBody then return none
    if (collectAppsB (fun e => e.isFVar && e.fvarId! == xsF.fvarId!) consBody).length != selfApps.length then return none
    if (collectAppsB (fun e => e.isApp && e.getAppFn.constName? == some f) nilBody).any (fun _ => true) then return none
    -- the equation theorem, applied to chosen arguments
    let k ← forallTelescope (← inferType (← mkConstWithFreshMVarLevels eqn0)) fun zs _ => return min zs.size all.size
    let eqnAppFor (args : List Expr) : MetaM Expr := do
      let mut t ← mkAppOptM eqn0 (((args.extract 0 k).map some).toArray)
      for a in args.extract k all.size do t ← mkCongrFun t a
      return t
    let othersIdx := (List.range all.size).filter (· != li)
    let otherTys ← othersIdx.mapM fun j => inferType all[j]!
    let γT := prodTyB otherTys
    let packVal ← packValB (othersIdx.map (all[·]!))
    let insertArgs (lv : Expr) (other : Nat → Expr) : List Expr :=
      all.toList.zipIdx.map fun (_, j) => if j == li then lv else other j
    -- f̂, ĝ, b̂ over the packed others
    let (fHat, gHat, bHat) ← withLocalDeclD `l listTy fun lF => withLocalDeclD `p γT fun pF => do
      let proj (j : Nat) : Expr := projOfB pF othersIdx.length (othersIdx.idxOf j)
      let fApp ← mkAppOptM f (((insertArgs lF proj).map some).toArray)
      let bBody := othersIdx.foldl (fun e j => e.replaceFVarId all[j]!.fvarId! (proj j)) nilBody
      withLocalDeclD `x elemTy fun xF2 => withLocalDeclD `acc resultTy fun accF => do
        let step1 := replSubB S accF consBody
        let step2 := step1.replaceFVarId xF.fvarId! xF2
        let step3 := othersIdx.foldl (fun e j => e.replaceFVarId all[j]!.fvarId! (proj j)) step2
        let fH := ← mkLambdaFVars #[lF, pF] fApp
        let bH := ← mkLambdaFVars #[pF] bBody
        let gH := ← mkLambdaFVars #[xF2, pF, accF] step3
        return (fH, gH, bH)
    -- the two equations, from the original equation at [] and x :: xs
    let (hnil, hcons) ← withLocalDeclD `p γT fun pF => withLocalDeclD `x elemTy fun xF2 => withLocalDeclD `xs listTy fun xsF2 => do
      let proj (j : Nat) : Expr := projOfB pF othersIdx.length (othersIdx.idxOf j)
      let nilApp := mkApp (mkConst ``List.nil [0]) elemTy
      let consApp := mkAppN (mkConst ``List.cons [0]) #[elemTy, xF2, xsF2]
      let h1 ← eqnAppFor (insertArgs nilApp proj)
      let h2 ← eqnAppFor (insertArgs consApp proj)
      let hn ← mkLambdaFVars #[pF] h1
      -- (in the form that `gHat` has: a match on a part of `x` is that by the kernel's rules, and takes Lean's unifier too long to see)
      let want ← mkEq (mkAppN fHat #[consApp, pF]) (mkAppN gHat #[xF2, pF, mkAppN fHat #[xsF2, pF]])
      let same := (Kernel.isDefEq (← getEnv) (← getLCtx) (← instantiateMVars (← inferType h2)) want).toOption.getD false
      let hc ← mkLambdaFVars #[xF2, xsF2, pF] (← if same then mkExpectedTypeHint h2 want else pure h2)
      return (hn, hc)
    let key ← mkAppM ``Leanto.Core.Loop.foldr_of_eq #[gHat, bHat, fHat, hnil, hcons]
    let eqnNew ← mkLambdaFVars (caps ++ ys) (mkAppN key #[all[li]!, packVal])
    let rhsNew ← withLocalDeclD `x elemTy fun xF2 => withLocalDeclD `acc resultTy fun accF => do
      let stepLam ← mkLambdaFVars #[xF2, accF] (mkAppN gHat #[xF2, packVal, accF])
      let bApp := mkApp bHat packVal
      mkAppM ``List.foldr #[stepLam, bApp, all[li]!]
    return some (rhsNew, eqnNew)

end Leanto.Frontend
