import Leanto.Lower.Basic
import Leanto.IR.Simplify

/-!
# Lowering: `do`-blocks (`Id`, `Except`, `Option`, `ForIn`, `ForIn'`)

Lowers `Bind.bind`, `SeqRight.seqRight`, `ForIn.forIn`, `ForIn'.forIn'`,
and local `__do_jp` join points directly from kernel `Expr` into clean
Core IR loops using only public `Lean.Meta` APIs.
-/

namespace Leanto.Lower

open Lean Meta
open Leanto.IR (Ty Stmt Arm)

/-- Callbacks into `Expr.lean` so `Do.lean` has zero circular imports. -/
structure DoHooks where
  normHead : Expr → FnM Expr
  unfoldMatcher? : Expr → MetaM (Option Expr)
  lowerVal : Expr → FnM (List Stmt × Leanto.IR.Expr)
  lowerTo : Expr → Dest → FnM (List Stmt)

/-! ## Helpers -/

private def isRecursorFn (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.recInfo _) => true
  | _ => false

private def isErasedTy (t : Expr) : MetaM Bool := do
  if ← isProp t then return true
  return (← whnfR t).isSort

private def isDoJpName (n : Name) : Bool :=
  n.eraseMacroScopes == `__do_jp

/-- Does every execution path through `b` leave the enclosing function
(`return_`, `unreachable_`, or a non-breaking `loop`)? -/
private partial def alwaysReturns (b : List Stmt) : Bool :=
  match b.getLast? with
  | some (.return_ _) | some .unreachable_ | some (.loop _) => true
  | some (.if_ _ t e) => alwaysReturns t && alwaysReturns e
  | some (.match_ _ _ arms d) =>
    !arms.isEmpty &&
    arms.all (fun | .mk _ _ ab => alwaysReturns ab) &&
    (d.map alwaysReturns).getD true
  | _ => false

/-- Does every execution path through `b` exit (never fall through to the next
statement)? Includes `.continue_`. -/
private partial def alwaysExits (b : List Stmt) : Bool :=
  match b.getLast? with
  | some (.return_ _) | some .continue_ | some .unreachable_ | some (.loop _) => true
  | some (.if_ _ t e) => alwaysExits t && alwaysExits e
  | some (.match_ _ _ arms d) =>
    !arms.isEmpty &&
    arms.all (fun | .mk _ _ ab => alwaysExits ab) &&
    (d.map alwaysExits).getD true
  | _ => false

/-- Does `b` contain a `Stmt.loop` (outside lambdas)? -/
private partial def hasLoopStmt (b : List Stmt) : Bool :=
  b.any fun
    | .loop _ => true
    | .if_ _ t e => hasLoopStmt t || hasLoopStmt e
    | .match_ _ _ arms d =>
      arms.any (fun | .mk _ _ ab => hasLoopStmt ab) || (d.map hasLoopStmt).getD false
    | _ => false

/-- Does `e` mention `ForInStep.done` (indicating an early loop exit)? -/
private def exprMentionsDone (e : Expr) : Bool :=
  (e.find? (·.isConstOf ``ForInStep.done)).isSome

mutual
/-- Free variables referenced in `e` that are not in `bound`. -/
private partial def freeVarsExpr (bound : Std.HashSet String) (acc : Std.HashSet String) :
    Leanto.IR.Expr → Std.HashSet String
  | .var n => if bound.contains n then acc else acc.insert n
  | .lit _ => acc
  | .call _ as | .prim _ as => as.foldl (freeVarsExpr bound) acc
  | .apply f as => as.foldl (freeVarsExpr bound) (freeVarsExpr bound acc f)
  | .field e _ => freeVarsExpr bound acc e
  | .construct _ _ as => as.foldl (fun a (_, e) => freeVarsExpr bound a e) acc
  | .lambda ps _ b =>
    let bound' := ps.foldl (fun s (n, _) => s.insert n) bound
    freeVarsBlock bound' acc b

private partial def freeVarsBlock (bound : Std.HashSet String) (acc : Std.HashSet String)
    (b : List Stmt) : Std.HashSet String :=
  (b.foldl (init := (bound, acc)) fun (bound, acc) st => match st with
    | .let_ n _ e | .var_ n _ e =>
      (bound.insert n, freeVarsExpr bound acc e)
    | .declare n _ => (bound.insert n, acc)
    | .assign ts =>
      let acc := ts.foldl (fun a (n, e) =>
        let a := if bound.contains n then a else a.insert n
        freeVarsExpr bound a e) acc
      (bound, acc)
    | .match_ sc _ arms d =>
      let acc := freeVarsExpr bound acc sc
      let acc := arms.foldl (fun a arm => match arm with
        | .mk _ bs ab =>
          let b' := bs.foldl (fun s (_, l) => s.insert l) bound
          freeVarsBlock b' a ab) acc
      let acc := match d with | some db => freeVarsBlock bound acc db | none => acc
      (bound, acc)
    | .if_ c t e =>
      let acc := freeVarsExpr bound acc c
      let acc := freeVarsBlock bound acc t
      let acc := freeVarsBlock bound acc e
      (bound, acc)
    | .loop lb => (bound, freeVarsBlock bound acc lb)
    | .return_ e => (bound, freeVarsExpr bound acc e)
    | .continue_ | .unreachable_ => (bound, acc)).2
end

private partial def collectTyVarsTy (acc : Std.HashSet String) : Ty → Std.HashSet String
  | .var n => acc.insert n
  | .list t | .array t | .option t => collectTyVarsTy acc t
  | .except e a | .prod e a | .map e a | .tmap e a => collectTyVarsTy (collectTyVarsTy acc e) a
  | .fn as r => as.foldl collectTyVarsTy (collectTyVarsTy acc r)
  | .named _ as => as.foldl collectTyVarsTy acc
  | _ => acc

mutual
private partial def collectTyVarsExpr (acc : Std.HashSet String) :
    Leanto.IR.Expr → Std.HashSet String
  | .lambda ps r b =>
    let acc := ps.foldl (fun a (_, t) => collectTyVarsTy a t) (collectTyVarsTy acc r)
    collectTyVarsBlock acc b
  | .call _ as | .prim _ as => as.foldl collectTyVarsExpr acc
  | .apply f as => as.foldl collectTyVarsExpr (collectTyVarsExpr acc f)
  | .field e _ => collectTyVarsExpr acc e
  | .construct _ _ as => as.foldl (fun a (_, e) => collectTyVarsExpr a e) acc
  | _ => acc

private partial def collectTyVarsBlock (acc : Std.HashSet String) (b : List Stmt) :
    Std.HashSet String :=
  b.foldl (init := acc) fun acc st => match st with
    | .let_ _ t e | .var_ _ t e => collectTyVarsExpr (collectTyVarsTy acc t) e
    | .declare _ t => collectTyVarsTy acc t
    | .assign ts => ts.foldl (fun a (_, e) => collectTyVarsExpr a e) acc
    | .match_ sc t arms d =>
      let acc := collectTyVarsExpr (collectTyVarsTy acc t) sc
      let acc := arms.foldl (fun a arm => match arm with | .mk _ _ ab => collectTyVarsBlock a ab) acc
      match d with | some db => collectTyVarsBlock acc db | none => acc
    | .if_ c t e => collectTyVarsBlock (collectTyVarsBlock (collectTyVarsExpr acc c) t) e
    | .loop lb => collectTyVarsBlock acc lb
    | .return_ e => collectTyVarsExpr acc e
    | .continue_ | .unreachable_ => acc
end

/-- Pick a fresh private helper name `<root>.loop` / `<root>.loop2` / … anchored
on the real Lean declaration so `moduleOf` maps it to the same module. -/
private partial def rootDeclName (env : Environment) (n : Name) : Name :=
  if (env.find? n).isSome then n
  else match n with
    | .str p _ => if p.isAnonymous then n else rootDeclName env p
    | _ => n

private def freshHelperName (self : Name) : FnM Name := do
  let env ← getEnv
  let root := rootDeclName env self
  let st ← getThe State
  let taken (cand : Name) : Bool :=
    st.fnSeen.contains cand || st.fns.any (·.name == cand) || (env.find? cand).isSome
  -- Reserve `<root>.loop` for `Leanto.Machine`; `Do` helpers use `loop1`, `loop2`, …
  let mut k := 1
  while taken (root.str s!"loop{k}") do
    k := k + 1
  return root.str s!"loop{k}"

/-- Collect types of local bindings in `b` so `Machine` knows every temp's type. -/
private partial def collectDoStmtTys (m : Std.HashMap String Ty) (b : List Stmt) : Std.HashMap String Ty :=
  b.foldl (init := m) fun m st => match st with
    | .let_ n t _ | .var_ n t _ | .declare n t => if m.contains n then m else m.insert n t
    | .if_ _ t e => collectDoStmtTys (collectDoStmtTys m t) e
    | .match_ _ _ arms d =>
      let m := arms.foldl (fun a arm => match arm with | .mk _ _ ab => collectDoStmtTys a ab) m
      match d with | some db => collectDoStmtTys m db | none => m
    | .loop lb => collectDoStmtTys m lb
    | _ => m

/-- Rewrite `stVar := v; continue` tail yields in a `forIn` step body into tail
calls to `helperName`, producing a loop-free body for `Leanto.Machine`. -/
private partial def yieldToTailCall (stVar : String) (mkCall : Leanto.IR.Expr → Leanto.IR.Expr) :
    List Stmt → Option (List Stmt)
  | [] => some []
  | .assign [(n, v)] :: .continue_ :: rest =>
    if n == stVar && rest.isEmpty then some [.return_ (mkCall v)] else none
  | .continue_ :: _ => none
  | .if_ c t e :: rest => do
    return .if_ c (← yieldToTailCall stVar mkCall t) (← yieldToTailCall stVar mkCall e) ::
      (← yieldToTailCall stVar mkCall rest)
  | .match_ sc ty arms d :: rest => do
    let arms' ← arms.mapM fun | .mk c bs ab => return Arm.mk c bs (← yieldToTailCall stVar mkCall ab)
    let d' ← match d with | some db => some <$> yieldToTailCall stVar mkCall db | none => pure none
    return .match_ sc ty arms' d' :: (← yieldToTailCall stVar mkCall rest)
  | .loop _ :: _ => none
  | st :: rest => do return st :: (← yieldToTailCall stVar mkCall rest)

/-- Is `e` a `MonadExcept.throw` / `MonadExceptOf.throw` / `Except.error`? -/
private def unwrapThrow? (dm : DoMonad) (e : Expr) : Option Expr :=
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn.constName? with
  | some ``MonadExcept.throw | some ``MonadExceptOf.throw =>
    if args.size >= 5 then some args.back! else none
  | some ``Except.error =>
    if (dm matches .except _) && args.size == 3 then some args[2]! else none
  | _ => none

/-- Is `e` a `Option.none` (or `Failure.failure` on `Option`) in an `Option` monad? -/
private def isOptionNone (dm : DoMonad) (e : Expr) : Bool :=
  if dm != .option then false
  else
    let fn := e.getAppFn
    match fn.constName? with
    | some ``Option.none | some ``Alternative.failure => true
    | _ => false

/-- Is `e` a `Pure.pure` (or `Except.ok` / `Option.some` in the matching monad)? -/
private def unwrapPure? (dm : DoMonad) (e : Expr) : Option Expr :=
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn.constName? with
  | some ``Pure.pure =>
    if args.size == 4 then some args[3]! else none
  | some ``Except.ok =>
    if (dm matches .except _) && args.size == 3 then some args[2]! else none
  | some ``Option.some =>
    if dm == .option && args.size == 2 then some args[1]! else none
  | _ => none

/-- A fall-through join point target (`have __do_jp := fun ... => jpBody`). -/
private structure JpTarget where
  fvar : FVarId
  arity : Nat
  /-- For each parameter index, `some (irName, irTy)` if live in `jpBody`. -/
  params : Array (Option (String × Ty))

/-- Is `body` immediately returning/yielding/done-ing `.bvar 0`, or directly
passing `.bvar 0` into the active `__do_jp`? -/
private def isDirectUseBVar0 (jp : Option JpTarget) (e : Expr) : Bool :=
  let e := e.consumeMData
  if e == .bvar 0 then true
  else if e.isAppOf ``Pure.pure && e.getAppNumArgs == 4 then
    let inner := e.getAppArgs[3]!.consumeMData
    inner == .bvar 0 ||
    ((inner.isAppOf ``ForInStep.yield || inner.isAppOf ``ForInStep.done) &&
      inner.getAppNumArgs == 2 && inner.getAppArgs[1]!.consumeMData == .bvar 0)
  else if e.isAppOf ``Except.ok && e.getAppNumArgs == 3 then
    let inner := e.getAppArgs[2]!.consumeMData
    inner == .bvar 0 ||
    ((inner.isAppOf ``ForInStep.yield || inner.isAppOf ``ForInStep.done) &&
      inner.getAppNumArgs == 2 && inner.getAppArgs[1]!.consumeMData == .bvar 0)
  else if e.isAppOf ``Option.some && e.getAppNumArgs == 2 then
    let inner := e.getAppArgs[1]!.consumeMData
    inner == .bvar 0 ||
    ((inner.isAppOf ``ForInStep.yield || inner.isAppOf ``ForInStep.done) &&
      inner.getAppNumArgs == 2 && inner.getAppArgs[1]!.consumeMData == .bvar 0)
  else if (e.isAppOf ``ForInStep.yield || e.isAppOf ``ForInStep.done) && e.getAppNumArgs == 2 then
    e.getAppArgs[1]!.consumeMData == .bvar 0
  else match jp with
    | some jt => e.getAppFn == .fvar jt.fvar && e.getAppArgs.any (·.consumeMData == .bvar 0)
    | none => false

/-- Does `e` require statement-level control flow (`Bind`, `ForIn`, `SeqRight`,
`ite`/`dite`/`cond`, matcher, `casesOn`, `rec`, `letE`)? -/
private def isControlFlowRhs (e : Expr) : FnM Bool := do
  let e := e.consumeMData
  if e.isLet then return true
  if e.getAppFn.isLambda && e.getAppNumArgs > 0 then return true
  if (← matchMatcherApp? e).isSome then return true
  let some c := e.getAppFn.constName? | return false
  if c == ``ite || c == ``dite || c == ``cond ||
     c == ``Bind.bind || c == ``SeqRight.seqRight ||
     c == ``ForIn.forIn || c == ``ForIn'.forIn' ||
     c.getString!.startsWith "_sparseCasesOn" || c.getString!.startsWith "match_" then
    return true
  let env ← getEnv
  return Lean.isCasesOnRecursor env c || isRecursorFn env c

/-- Check that `jp` only appears in tail-call position in `e` (and never in
arguments, conditions, scrutinees, `let` RHSs, or nested loops). -/
private partial def isTailOnlyJp (jp : FVarId) (arity : Nat) (e : Expr) : FnM Bool := do
  let e := e.consumeMData
  if !e.containsFVar jp then return true
  if e.getAppFn == .fvar jp then
    return e.getAppNumArgs == arity && e.getAppArgs.all (!·.containsFVar jp)
  match e with
  | .letE _ _ v b _ =>
    if v.containsFVar jp then return false
    isTailOnlyJp jp arity b
  | .app (.lam _ _ b _) v =>
    if v.containsFVar jp then return false
    isTailOnlyJp jp arity b
  | _ =>
    if let some mapp ← matchMatcherApp? e then
      if mapp.discrs.any (·.containsFVar jp) then return false
      if mapp.motive.containsFVar jp then return false
      for alt in mapp.alts do
        let ok ← lambdaTelescope alt fun _ b => isTailOnlyJp jp arity b
        if !ok then return false
      return true
    let some c := e.getAppFn.constName? | return false
    let args := e.getAppArgs
    if c == ``ite && args.size == 5 then
      if args[2]!.containsFVar jp then return false
      return (← isTailOnlyJp jp arity args[3]!) && (← isTailOnlyJp jp arity args[4]!)
    if c == ``dite && args.size == 5 then
      if args[2]!.containsFVar jp then return false
      let okT ← lambdaTelescope args[3]! fun _ b => isTailOnlyJp jp arity b
      let okF ← lambdaTelescope args[4]! fun _ b => isTailOnlyJp jp arity b
      return okT && okF
    if c == ``cond && args.size == 4 then
      if args[1]!.containsFVar jp then return false
      return (← isTailOnlyJp jp arity args[2]!) && (← isTailOnlyJp jp arity args[3]!)
    if c == ``Bind.bind && args.size == 6 then
      if args[4]!.containsFVar jp then return false
      let cont := args[5]!.consumeMData
      if cont == .fvar jp && arity == 1 then return true
      match cont with
      | .lam _ _ b _ => return ← isTailOnlyJp jp arity b
      | _ => return false
    if c == ``SeqRight.seqRight && args.size == 6 then
      if args[4]!.containsFVar jp then return false
      let mb := args[5]!.consumeMData
      match mb with
      | .lam _ _ b _ => return ← isTailOnlyJp jp arity b
      | _ => return mb == .fvar jp && arity == 1
    let env ← getEnv
    if Lean.isCasesOnRecursor env c then
      let indName := c.getPrefix
      let some (.inductInfo iv) := env.find? indName | return false
      let scrutIdx := iv.numParams + 1
      let altsStart := iv.numParams + 2
      let altsEnd := altsStart + iv.ctors.length
      if args.size < altsEnd then return false
      if args[scrutIdx]!.containsFVar jp then return false
      for i in [altsStart:altsEnd] do
        let ok ← lambdaTelescope args[i]! fun _ b => isTailOnlyJp jp arity b
        if !ok then return false
      for i in [altsEnd:args.size] do
        if args[i]!.containsFVar jp then return false
      return true
    return false

/-- Emit the assignments for a tail call `jp a_0 ... a_{k-1}`. -/
private def lowerJpJump (h : DoHooks) (jt : JpTarget) (args : Array Expr) : FnM (List Stmt) := do
  let mut pre : List Stmt := []
  let mut assigns : List (String × Leanto.IR.Expr) := []
  for i in [0:jt.params.size] do
    if let some (vnm, _) := jt.params[i]! then
      if let some a := args[i]? then
        let (p, v) ← h.lowerVal a
        pre := pre ++ p
        assigns := assigns ++ [(vnm, v)]
  if assigns.isEmpty then return pre
  return pre ++ [.assign assigns]

/-- Classification of collections supported (or explicitly rejected) by `forIn` / `forIn'`. -/
private inductive ForInColl where
  | seq (xsTy : Ty) (xsExpr : Expr)
  | range (startExpr stopExpr stepExpr : Expr) (inclusive : Bool) (stepAlwaysPos : Bool)
  | rangeStruct (rangeExpr : Expr)
  | prangeStruct (rangeExpr : Expr) (hasLower : Bool) (lowerOpen : Bool) (inclusive : Bool)

private def classifyCollection (h : DoHooks) (xsExpr : Expr) (elemTy : Ty) : FnM ForInColl := do
  let xsN ← h.normHead xsExpr
  let rawCollTy ← inferType xsN
  let collTy ← whnfR rawCollTy
  -- Explicit rejections with clear diagnostics
  let isSubarray :=
    rawCollTy.isAppOf ``Subarray ||
    collTy.isAppOf ``Subarray ||
    xsN.isAppOf ``Array.toSubarray ||
    (collTy.isAppOf ``Std.Slice && collTy.getAppArgs.any (·.isAppOf ``Std.Slice.Internal.SubarrayData))
  if isSubarray then
    throwError "`for` over a `Subarray` (`arr[a:b]`) is not supported yet: loop over `arr.extract a b` instead"
  if collTy.isAppOf ``Std.Iter || collTy.isAppOf ``Std.IterM then
    throwError "Lean's iterators (`Std.Iter`: `s.split p` in a `for` loop or a fold, `(s.split p).map f`, `s.positions`, `s.chars`, …) are not supported, except the pieces of a split as a list: take `(s.split p).toList` (or `toArray`) and loop over that, or `s.toList` for the characters"
  -- An ordered map or set loops over its entries (or keys) in key order: the list
  -- `Std.TreeMap.toList` (`Std.TreeSet.toList`) lowers to (docs/design.md §3.3.1)
  if collTy.isAppOf ``Std.TreeMap && collTy.getAppNumArgs == 3 then
    let as := collTy.getAppArgs
    let lst := mkAppN (mkConst ``Std.TreeMap.toList collTy.getAppFn.constLevels!) (as ++ #[xsN])
    return .seq (.list elemTy) lst
  if collTy.isAppOf ``Std.TreeSet && collTy.getAppNumArgs == 2 then
    let as := collTy.getAppArgs
    let lst := mkAppN (mkConst ``Std.TreeSet.toList collTy.getAppFn.constLevels!) (as ++ #[xsN])
    return .seq (.list elemTy) lst
  if collTy.isAppOf ``Std.HashMap || collTy.isAppOf ``Std.DHashMap then
    throwError "`for` over `Std.HashMap` is not supported: iteration order depends on Lean's hash table layout, which is not reproduced by generated code. Change the map's type to `Std.TreeMap K V`, which loops over its entries in key order in every language (`insert`, `get?`, `getD`, `contains` and `erase` keep their names; write `getD` for `m[k]!`, which `Std.TreeMap` does not have yet). Its keys must be `Nat`, `Int`, `String`, `Char`, `Bool` or `UIntN`; for other keys (pairs, structures, enums), keep a list of the keys alongside the map instead"
  if collTy.isAppOf ``Std.HashSet then
    throwError "`for` over `Std.HashSet` is not supported: iteration order depends on Lean's hash table layout, which is not reproduced by generated code. Change the set's type to `Std.TreeSet K`, which loops over its elements in key order in every language (`insert`, `contains`, `erase` and `size` keep their names). Its elements must be `Nat`, `Int`, `String`, `Char`, `Bool` or `UIntN`; for other elements (pairs, structures, enums), keep a list of the elements alongside the set instead"
  -- Supported sequence types
  if collTy.isAppOf ``Array || collTy.isAppOf ``Vector || collTy.isConstOf ``ByteArray then
    return .seq (.array elemTy) xsN
  if collTy.isAppOf ``List then
    return .seq (.list elemTy) xsN
  -- Legacy `Std.Legacy.Range` (`[:n]`, `[a:b]`, `[a:b:step]`)
  if collTy.isConstOf ``Std.Legacy.Range then
    if xsN.isAppOf ``Std.Legacy.Range.mk && xsN.getAppNumArgs == 4 then
      let as := xsN.getAppArgs
      return .range as[0]! as[1]! as[2]! false false
    return .rangeStruct xsN
  -- Lean 4.36 polymorphic `Nat` ranges (`a...b`, `a...=b`, `a<...b`, `a<...=b`, `...b`, `...=b`)
  if elemTy == .nat then
    let zero := Expr.lit (.natVal 0)
    let one := Expr.lit (.natVal 1)
    let succOf (x : Expr) : Expr := mkApp (.const ``Nat.succ []) x
    if collTy.isAppOf ``Std.Rco then
      if xsN.isAppOf ``Std.Rco.mk && xsN.getAppNumArgs == 3 then
        let as := xsN.getAppArgs
        return .range as[1]! as[2]! one false true
      return .prangeStruct xsN true false false
    if collTy.isAppOf ``Std.Rcc then
      if xsN.isAppOf ``Std.Rcc.mk && xsN.getAppNumArgs == 3 then
        let as := xsN.getAppArgs
        return .range as[1]! as[2]! one true true
      return .prangeStruct xsN true false true
    if collTy.isAppOf ``Std.Roo then
      if xsN.isAppOf ``Std.Roo.mk && xsN.getAppNumArgs == 3 then
        let as := xsN.getAppArgs
        return .range (succOf as[1]!) as[2]! one false true
      return .prangeStruct xsN true true false
    if collTy.isAppOf ``Std.Roc then
      if xsN.isAppOf ``Std.Roc.mk && xsN.getAppNumArgs == 3 then
        let as := xsN.getAppArgs
        return .range (succOf as[1]!) as[2]! one true true
      return .prangeStruct xsN true true true
    if collTy.isAppOf ``Std.Rio then
      if xsN.isAppOf ``Std.Rio.mk && xsN.getAppNumArgs == 2 then
        let as := xsN.getAppArgs
        return .range zero as[1]! one false true
      return .prangeStruct xsN false false false
    if collTy.isAppOf ``Std.Ric then
      if xsN.isAppOf ``Std.Ric.mk && xsN.getAppNumArgs == 2 then
        let as := xsN.getAppArgs
        return .range zero as[1]! one true true
      return .prangeStruct xsN false false true
  throwError "`for` over `{← ppExpr collTy}` is not supported yet: loop over a `List`, `Array`, or `Nat` range instead"

/-- Peel element, optional membership proof (`ForIn'`), and state binders of a
`forIn` / `forIn'` body, keeping the proof variable in the Meta local context
so `inferType` on proof-carrying operations (e.g. `entries[k]`) succeeds. -/
private def withForInBody (elemTyExpr stTyExpr bodyExpr : Expr)
    (k : Name → Name → Expr → Expr → Expr → FnM α) : FnM α := do
  let body := bodyExpr.consumeMData
  match body with
  | .lam n1 _ b1 _ =>
    withLocalDeclD n1 elemTyExpr fun elemX => do
      let b1 := (b1.instantiate1 elemX).consumeMData
      match b1 with
      | .lam n2 t2 b2 _ =>
        if ← isProp t2 then
          withLocalDeclD n2 t2 fun hX => do
            let b2 := (b2.instantiate1 hX).consumeMData
            match b2 with
            | .lam n3 _ b3 _ =>
              withLocalDeclD n3 stTyExpr fun stX =>
                k n1 n3 elemX stX (b3.instantiate1 stX)
            | _ =>
              withLocalDeclD `s stTyExpr fun stX =>
                k n1 `s elemX stX (mkApp b2 stX)
        else
          withLocalDeclD n2 stTyExpr fun stX =>
            k n1 n2 elemX stX (b2.instantiate1 stX)
      | _ =>
        let b1Ty ← whnfR (← inferType b1)
        match b1Ty with
        | .forallE nh hTy _ _ =>
          if ← isProp hTy then
            withLocalDeclD nh hTy fun hX =>
              withLocalDeclD `s stTyExpr fun stX =>
                k n1 `s elemX stX (mkApp2 b1 hX stX)
          else
            withLocalDeclD `s stTyExpr fun stX =>
              k n1 `s elemX stX (mkApp b1 stX)
        | _ =>
          withLocalDeclD `s stTyExpr fun stX =>
            k n1 `s elemX stX (mkApp b1 stX)
  | _ =>
    let bodyTy ← whnfR (← inferType body)
    withLocalDeclD `x elemTyExpr fun elemX => do
      let after1 ← whnfR (match bodyTy with | .forallE _ _ b _ => b.instantiate1 elemX | _ => bodyTy)
      match after1 with
      | .forallE nh hTy _ _ =>
        if ← isProp hTy then
          withLocalDeclD nh hTy fun hX =>
            withLocalDeclD `s stTyExpr fun stX =>
              k `x `s elemX stX (mkApp3 body elemX hX stX)
        else
          withLocalDeclD `s stTyExpr fun stX =>
            k `x `s elemX stX (mkApp2 body elemX stX)
      | _ =>
        withLocalDeclD `s stTyExpr fun stX =>
          k `x `s elemX stX (mkApp2 body elemX stX)

/-- Count recursive fields of `ctorName` in `indName` (for non-recursive `T.rec`). -/
private def countRecFields (env : Environment) (indName ctorName : Name) : Nat :=
  match env.find? ctorName with
  | some (.ctorInfo cv) => Id.run do
    let mut e := cv.type
    for _ in [0:cv.numParams] do
      match e with | .forallE _ _ b _ => e := b | _ => break
    let mut n := 0
    for _ in [0:cv.numFields] do
      match e with
      | .forallE _ d b _ =>
        if d.getAppFn.isConstOf indName then n := n + 1
        e := b
      | _ => break
    return n
  | _ => 0

private partial def peelTrailingProps (cur : Expr) (extra : Array Expr)
    (cont : Expr → FnM (List Stmt)) : FnM (List Stmt) := do
  match cur.consumeMData with
  | .lam pnm pTy pb _ =>
    if ← isProp pTy then
      withLocalDeclD pnm pTy fun px => peelTrailingProps (pb.instantiate1 px) extra cont
    else
      cont (mkAppN cur extra).headBeta
  | e => cont (mkAppN e extra).headBeta

private partial def collectJpParams (outerJp : Option JpTarget) (cur : Expr)
    (acc : Array (Option (String × Ty)))
    (lowerBody : Option JpTarget → Expr → FnM (List Stmt)) :
    FnM (Array (Option (String × Ty)) × List Stmt) := do
  match cur.consumeMData with
  | .lam pnm pTy pb _ =>
    if ← isErasedTy pTy then
      withLocalDeclD pnm pTy fun px =>
        collectJpParams outerJp (pb.instantiate1 px) (acc.push none) lowerBody
    else
      let irT ← ty pTy
      withLocalDeclD pnm pTy fun px => do
        let vnm ← bindVar px.fvarId! pnm irT
        collectJpParams outerJp (pb.instantiate1 px) (acc.push (some (vnm, irT))) lowerBody
  | jpBody =>
    let jpStmts ← lowerBody outerJp jpBody
    return (acc, jpStmts)

/-- Lower `T.casesOn` or a non-recursive `T.rec` with an arbitrary arm continuation
`cont`, shared by both `lowerDoExpr` and `lowerForInStep`. -/
private def lowerCasesOnWith (h : DoHooks) (c : Name) (args : Array Expr)
    (cont : Expr → FnM (List Stmt)) : FnM (List Stmt) := do
  let env ← getEnv
  let isRec := isRecursorFn env c
  let indName := c.getPrefix
  let splitArgs (numParams nCtors : Nat) : Expr × Array Expr × Array Expr :=
    if isRec then
      let alts := args.extract (numParams + 1) (numParams + 1 + nCtors)
      let scrut := args[numParams + 1 + nCtors]!
      let extra := args.extract (numParams + 2 + nCtors) args.size
      (scrut, alts, extra)
    else
      let scrut := args[numParams + 1]!
      let alts := args.extract (numParams + 2) (numParams + 2 + nCtors)
      let extra := args.extract (numParams + 2 + nCtors) args.size
      (scrut, alts, extra)
  let dropIh (arm : Expr) (nIh : Nat) (extra : Array Expr) : FnM Expr := do
    let mut cur := arm.consumeMData
    if isRec then
      for _ in [0:nIh] do
        match cur with
        | .lam _ _ b _ =>
          if b.hasLooseBVar 0 then throwError "recursive hypothesis used in `{c}` (not a case split)"
          cur := b.instantiate1 (.const ``Unit.unit [])
        | _ => break
    return (mkAppN cur extra).headBeta
  let peelOne (arm : Expr) (tExpr : Expr) (t : Ty) (nIh : Nat) (extra : Array Expr) :
      FnM (String × List Stmt) := do
    let (nm, bFn) : Name × (Expr → Expr) := match arm.consumeMData with
      | .lam nm _ b _ => (nm, fun x => b.instantiate1 x)
      | _ => (`v, fun x => mkApp arm x)
    withLocalDeclD nm tExpr fun x => do
      let vnm ← bindVar x.fvarId! nm t
      let body ← dropIh (bFn x) nIh extra
      return (vnm, ← cont body)
  let peelOnePlusProps (arm : Expr) (tExpr : Expr) (t : Ty) (extra : Array Expr) :
      FnM (String × List Stmt) := do
    let (nm, bFn) : Name × (Expr → Expr) := match arm.consumeMData with
      | .lam nm _ b _ => (nm, fun x => b.instantiate1 x)
      | _ => (`v, fun x => mkApp arm x)
    withLocalDeclD nm tExpr fun x => do
      let vnm ← bindVar x.fvarId! nm t
      return (vnm, ← peelTrailingProps (bFn x) extra cont)
  let peelTwo (arm : Expr) (t1E : Expr) (t1 : Ty) (t2E : Expr) (t2 : Ty) (nIh : Nat)
      (extra : Array Expr) : FnM (String × String × List Stmt) := do
    let (n1, n2, bFn) : Name × Name × (Expr → Expr → Expr) := match arm.consumeMData with
      | .lam n1 _ (.lam n2 _ b _) _ => (n1, n2, fun x y => (b.instantiate1 y).instantiate1 x)
      | .lam n1 _ b _ => (n1, `b, fun x y => mkApp (b.instantiate1 x) y)
      | _ => (`a, `b, fun x y => mkApp2 arm x y)
    withLocalDeclD n1 t1E fun x1 =>
      withLocalDeclD n2 t2E fun x2 => do
        let v1 ← bindVar x1.fvarId! n1 t1
        let v2 ← bindVar x2.fvarId! n2 t2
        let body ← dropIh (bFn x1 x2) nIh extra
        return (v1, v2, ← cont body)
  let rec peelStruct (cur : Expr) (rest : List (Option String)) (scV : Leanto.IR.Expr)
      (extra : Array Expr) (binds : List Stmt) : FnM (List Stmt × List Stmt) := do
    match rest, cur.consumeMData with
    | [], e => return (binds, ← cont (mkAppN e extra).headBeta)
    | none :: rs, .lam nm fTy b _ =>
      withLocalDeclD nm fTy fun x => peelStruct (b.instantiate1 x) rs scV extra binds
    | some fname :: rs, .lam nm fTy b _ =>
      let irT ← ty fTy
      withLocalDeclD nm fTy fun x => do
        let vnm ← bindVar x.fvarId! nm irT
        peelStruct (b.instantiate1 x) rs scV extra (binds ++ [.let_ vnm irT (.field scV fname)])
    | _, e => return (binds, ← cont (mkAppN e extra).headBeta)
  let rec peelCtor (cur : Expr) (rest : List (Option String)) (nIh : Nat)
      (extra : Array Expr) (bs : List (String × String)) :
      FnM (List (String × String) × List Stmt) := do
    match rest, cur.consumeMData with
    | [], e =>
      let body ← dropIh e nIh extra
      return (bs, ← cont body)
    | none :: rs, .lam nm fTy b _ =>
      withLocalDeclD nm fTy fun x => peelCtor (b.instantiate1 x) rs nIh extra bs
    | some fname :: rs, .lam nm fTy b _ =>
      let irT ← ty fTy
      withLocalDeclD nm fTy fun x => do
        let vnm ← bindVar x.fvarId! nm irT
        peelCtor (b.instantiate1 x) rs nIh extra (bs ++ [(fname, vnm)])
    | _, e =>
      let body ← dropIh e nIh extra
      return (bs, ← cont body)
  match indName with
  | ``Unit | ``PUnit =>
    let (_, alts, extra) := splitArgs 0 1
    cont (← dropIh alts[0]! 0 extra)
  | ``Bool =>
    let (scrut, alts, extra) := splitArgs 0 2
    let (pre, cond) ← h.lowerVal scrut
    let fBody ← cont (← dropIh alts[0]! 0 extra)
    let tBody ← cont (← dropIh alts[1]! 0 extra)
    return pre ++ [.if_ cond tBody fBody]
  | ``Nat =>
    let (scrut, alts, extra) := splitArgs 0 2
    let (pre, scV) ← h.lowerVal scrut
    let zS ← cont (← dropIh alts[0]! 0 extra)
    let sArm := alts[1]!.consumeMData
    let sS ← match sArm with
      | .lam nm t b _ =>
        withLocalDeclD nm t fun x => do
          let vnm ← bindVar x.fvarId! nm .nat
          let body ← dropIh (b.instantiate1 x) 1 extra
          let rest ← cont body
          pure (.let_ vnm .nat (.prim "nat_sub" [scV, .lit (.nat 1)]) :: rest)
      | _ => cont (← dropIh (mkApp sArm (.lit (.natVal 0))) 1 extra)
    return pre ++ [.if_ (.prim "nat_eq" [scV, .lit (.nat 0)]) zS sS]
  | ``Option =>
    let aTyExpr := args[0]!
    let aTy ← ty aTyExpr
    let (scrut, alts, extra) := splitArgs 1 2
    let (pre, scV) ← h.lowerVal scrut
    let nS ← cont (← dropIh alts[0]! 0 extra)
    let (xnm, sS) ← peelOne alts[1]! aTyExpr aTy 0 extra
    return pre ++ [.match_ scV (.option aTy) [.mk "none" [] nS, .mk "some" [("val", xnm)] sS] none]
  | ``List =>
    let aTyExpr := args[0]!
    let aTy ← ty aTyExpr
    let listTyExpr := mkApp (.const ``List [.zero]) aTyExpr
    let (scrut, alts, extra) := splitArgs 1 2
    let (pre, scV) ← h.lowerVal scrut
    let nS ← cont (← dropIh alts[0]! 0 extra)
    let (hnm, tnm, cS) ← peelTwo alts[1]! aTyExpr aTy listTyExpr (.list aTy) (if isRec then 1 else 0) extra
    return pre ++ [.match_ scV (.list aTy) [.mk "nil" [] nS, .mk "cons" [("head", hnm), ("tail", tnm)] cS] none]
  | ``Except =>
    let eTyExpr := args[0]!; let aTyExpr := args[1]!
    let eTy ← ty eTyExpr; let aTy ← ty aTyExpr
    let (scrut, alts, extra) := splitArgs 2 2
    let (pre, scV) ← h.lowerVal scrut
    let (enm, eS) ← peelOne alts[0]! eTyExpr eTy 0 extra
    let (anm, oS) ← peelOne alts[1]! aTyExpr aTy 0 extra
    return pre ++ [.match_ scV (.except eTy aTy) [.mk "error" [("error", enm)] eS, .mk "ok" [("ok", anm)] oS] none]
  | ``Prod | ``MProd =>
    let aTyExpr := args[0]!; let bTyExpr := args[1]!
    let aTy ← ty aTyExpr; let bTy ← ty bTyExpr
    let (scrut, alts, extra) := splitArgs 2 1
    let (pre, scV) ← h.lowerVal scrut
    let (anm, bnm, bodyS) ← peelTwo alts[0]! aTyExpr aTy bTyExpr bTy 0 extra
    return pre ++ [.let_ anm aTy (.prim "prod_fst" [scV]), .let_ bnm bTy (.prim "prod_snd" [scV])] ++ bodyS
  | ``Decidable | ``Subtype | ``Fin | ``Array | ``Vector =>
    let numP := if indName == ``Decidable || indName == ``Fin || indName == ``Array then 1 else 2
    let (scrut, alts, extra) := splitArgs numP 1
    let (pre, scV) ← h.lowerVal scrut
    let scTyExpr ← if indName == ``Decidable then pure (mkConst ``Bool []) else inferType scrut
    let scTy ← if indName == ``Decidable then pure Ty.bool else ty scTyExpr
    let (vnm, bodyS) ← peelOnePlusProps alts[0]! scTyExpr scTy extra
    return pre ++ [.let_ vnm scTy scV] ++ bodyS
  | _ =>
    let info ← ensureType indName
    let nCtors := info.ctors.length
    let (scrut, alts, extra) := splitArgs info.numParams nCtors
    let (pre, scV) ← h.lowerVal scrut
    let scTy ← tyOfExpr scrut
    if info.isStruct then
      let (_, flds) := info.ctors.head!
      let (binds, bodyS) ← peelStruct alts[0]! flds scV extra []
      return pre ++ binds ++ bodyS
    else
      let mut arms : List Arm := []
      for ((cname, flds), i) in info.ctors.zipIdx do
        let rawCtor := sanitizeField cname
        let nIh := if isRec then countRecFields env indName cname else 0
        let (bs, bS) ← peelCtor alts[i]! flds nIh extra []
        arms := arms ++ [.mk rawCtor bs bS]
      return pre ++ [.match_ scV scTy arms none]

/-- Lower a local `__do_jp` binding (`have __do_jp := fun ... => jpBody; main`)
as a fall-through join point (zero code duplication!) when safe, or fall back
to inlining when `main` also references an outer join point or uses `jp` in a
non-tail position. -/
private def lowerDoJp (outerJp : Option JpTarget) (nm : Name) (t v body : Expr)
    (lowerBody : Option JpTarget → Expr → FnM (List Stmt)) : FnM (List Stmt) := do
  -- Only shadow `outerJp` with a fall-through target if `body` never jumps to `outerJp`.
  let canShadow := match outerJp with
    | none => true
    | some o => !body.containsFVar o.fvar
  if !canShadow then
    return ← lowerBody outerJp (body.instantiate1 v).headBeta
  -- Peel `v`'s lambda parameters and check that `jp` is only called in tail position.
  withLocalDeclD nm t fun jpFVar => do
    let main := body.instantiate1 jpFVar
    if !main.containsFVar jpFVar.fvarId! then
      return ← lowerBody outerJp main
    -- Count lambda arity of `v` first so we can check `isTailOnlyJp` before binding.
    let rec lamArity : Expr → Nat
      | .mdata _ e => lamArity e
      | .lam _ _ b _ => 1 + lamArity b
      | _ => 0
    let arity := lamArity v
    if arity == 0 || !(← isTailOnlyJp jpFVar.fvarId! arity main) then
      return ← lowerBody outerJp (body.instantiate1 v).headBeta
    let (rawParams, jpStmts) ← collectJpParams outerJp v #[] lowerBody
    let usedInJp := Leanto.IR.countBlock none {} jpStmts
    let liveParams := rawParams.map fun
      | some (vnm, irT) => if usedInJp.contains vnm then some (vnm, irT) else none
      | none => none
    let jt : JpTarget := { fvar := jpFVar.fvarId!, arity, params := liveParams }
    let mainStmts ← lowerBody (some jt) main
    if alwaysExits mainStmts then
      return mainStmts
    let decls := liveParams.toList.filterMap fun
      | some (vnm, irT) => some (Stmt.declare vnm irT)
      | none => none
    return decls ++ mainStmts ++ jpStmts

mutual

/-- Lower a `do`-block expression (`Bind.bind`, `SeqRight.seqRight`, `ForIn`,
`ForIn'`, `__do_jp`, `if`/`dite`/`cond`, `match`/`casesOn`, `throw`, `pure`)
into `dest`. -/
partial def lowerDoExpr (h : DoHooks) (dm : DoMonad) (jp : Option JpTarget) (e : Expr)
    (dest : Dest) : FnM (List Stmt) := withReader (fun c => { c with inDo := true }) do
  let e ← h.normHead e
  -- Fall-through call to active `__do_jp`
  if let some jt := jp then
    if e.getAppFn == .fvar jt.fvar && e.getAppNumArgs == jt.arity then
      return ← lowerJpJump h jt e.getAppArgs
  -- `let` / `have` bindings
  if let .letE nm t v body _ := e then
    return ← lowerDoLet h dm jp nm t v body dest
  if let .app (.lam nm t body _) v := e then
    return ← lowerDoLet h dm jp nm t v body dest
  if e.getAppFn.isLambda && e.getAppNumArgs > 0 then
    return ← lowerDoExpr h dm jp e.headBeta dest
  if let some unfolded ← h.unfoldMatcher? e then
    return ← lowerDoExpr h dm jp unfolded dest
  let fn := e.getAppFn
  let args := e.getAppArgs
  if let some c := fn.constName? then
    if c == ``False.elim || c == ``False.rec || c == ``Empty.elim || c == ``absurd ||
       c.getString!.endsWith "noConfusion" then
      return [.unreachable_]
    if c == ``ite && args.size == 5 then
      let (pre, cond) ← h.lowerVal args[2]!
      let tS ← lowerDoExpr h dm jp args[3]! dest
      let fS ← lowerDoExpr h dm jp args[4]! dest
      return pre ++ [.if_ cond tS fS]
    if c == ``dite && args.size == 5 then
      let (pre, cond) ← h.lowerVal args[2]!
      let tS ← lambdaTelescope args[3]! fun _ b => lowerDoExpr h dm jp b dest
      let fS ← lambdaTelescope args[4]! fun _ b => lowerDoExpr h dm jp b dest
      return pre ++ [.if_ cond tS fS]
    if c == ``cond && args.size == 4 then
      let (pre, cond) ← h.lowerVal args[1]!
      let tS ← lowerDoExpr h dm jp args[2]! dest
      let fS ← lowerDoExpr h dm jp args[3]! dest
      return pre ++ [.if_ cond tS fS]
    if let some evExpr := unwrapThrow? dm e then
      let (pre, ev) ← h.lowerVal evExpr
      return pre ++ deliver dest (.prim "except_error" [ev])
    if isOptionNone dm e then
      return deliver dest (.prim "option_none" [])
    if let some vExpr := unwrapPure? dm e then
      let (pre, v) ← h.lowerVal vExpr
      match dm with
      | .id => return pre ++ deliver dest v
      | .except _ => return pre ++ deliver dest (.prim "except_ok" [v])
      | .option =>
        let boxed ← try pure (← tyOfExpr vExpr).nullable catch _ => pure false
        return pre ++ deliver dest (.prim (if boxed then "option_some_boxed" else "option_some") [v])
    if c == ``Bind.bind && args.size == 6 then
      if let some dm' ← detectMonad args[0]! then
        return ← lowerBindWith h dm' jp args[2]! args[4]! args[5]! dest
    if c == ``SeqRight.seqRight && args.size == 6 then
      if let some dm' ← detectMonad args[0]! then
        return ← lowerSeqRightWith h dm' jp args[2]! args[4]! args[5]! dest
    if c == ``ForIn.forIn && args.size == 8 then
      if let some dm' ← detectMonad args[0]! then
        return ← lowerForIn h dm' args[2]! args[4]! args[5]! args[6]! args[7]! dest
    if c == ``ForIn'.forIn' && args.size == 9 then
      if let some dm' ← detectMonad args[0]! then
        return ← lowerForIn h dm' args[2]! args[5]! args[6]! args[7]! args[8]! dest
    let env ← getEnv
    if Lean.isCasesOnRecursor env c || isRecursorFn env c then
      return ← lowerCasesOnWith h c args (lowerDoExpr h dm jp · dest)
  h.lowerTo e dest

/-- Lower a `let` / `have` inside a `do`-block (supporting `__do_jp`, pure RHSs,
and monadic/control-flow RHSs such as `Id.run do ...`, `if`, `match`, `forIn`). -/
partial def lowerDoLet (h : DoHooks) (dm : DoMonad) (jp : Option JpTarget)
    (nm : Name) (t v body : Expr) (dest : Dest) : FnM (List Stmt) := do
  if ← isErasedTy t then
    return ← lowerDoExpr h dm jp (body.instantiate1 v) dest
  if isDoJpName nm then
    return ← lowerDoJp jp nm t v body (fun j e => lowerDoExpr h dm j e dest)
  let irT ← ty t
  let vN ← h.normHead v
  if ← isControlFlowRhs vN then
    let rhsDm := match irT with | .except errTy _ => DoMonad.except errTy | .option _ => .option | _ => .id
    return ← withLocalDeclD nm t fun x => do
      let vnm ← bindVar x.fvarId! nm irT (isTemp := isTempBinder nm)
      let rhsStmts ← lowerDoExpr h rhsDm none vN (.assign vnm [])
      let rest ← lowerDoExpr h dm jp (body.instantiate1 x) dest
      return .declare vnm irT :: rhsStmts ++ rest
  let (pre, vE) ← h.lowerVal vN
  let markTemp := isTempBinder nm || (vE matches .var _) || isDirectUseBVar0 jp body
  withLocalDeclD nm t fun x => do
    let vnm ← bindVar x.fvarId! nm irT (isTemp := markTemp)
    let rest ← lowerDoExpr h dm jp (body.instantiate1 x) dest
    return pre ++ (.let_ vnm irT vE :: rest)

partial def lowerBindWith (h : DoHooks) (dm : DoMonad) (jp : Option JpTarget)
    (aTy ma cont : Expr) (dest : Dest) : FnM (List Stmt) := do
  let maN ← h.normHead ma
  -- Direct `throw` / `none`: short-circuit without lowering `cont`
  if let some evExpr := unwrapThrow? dm maN then
    let (pre, ev) ← h.lowerVal evExpr
    return pre ++ deliver dest (.prim "except_error" [ev])
  if isOptionNone dm maN then
    return deliver dest (.prim "option_none" [])
  let irATy ← ty aTy
  let (xName, bodyFn) : Name × (Expr → Expr) := match cont.consumeMData with
    | .lam nm _ b _ => (nm, fun x => b.instantiate1 x)
    | _ => (`v, fun x => mkApp cont x)
  -- Direct `pure`: avoid redundant `except_ok` / `option_some` boxing/unboxing
  if let some vExpr := unwrapPure? dm maN then
    let (pre, vE) ← h.lowerVal vExpr
    let markTemp := isTempBinder xName || (vE matches .var _)
    return ← withLocalDeclD xName aTy fun x => do
      let xnm ← bindVar x.fvarId! xName irATy (isTemp := markTemp)
      let kStmts ← lowerDoExpr h dm jp (bodyFn x) dest
      return pre ++ (.let_ xnm irATy vE :: kStmts)
  withLocalDeclD xName aTy fun x => do
    let xnm ← bindVar x.fvarId! xName irATy (isTemp := isTempBinder xName)
    let kStmts ← lowerDoExpr h dm jp (bodyFn x) dest
    match dm with
    | .id => lowerDoExpr h dm none maN (.bind xnm irATy kStmts)
    | .except errTy =>
      let errExit (ev : Leanto.IR.Expr) := deliver dest (.prim "except_error" [ev])
      lowerDoExpr h dm none maN (.bindExcept xnm irATy errTy kStmts errExit)
    | .option =>
      let noneExit := deliver dest (.prim "option_none" [])
      lowerDoExpr h dm none maN (.bindOption xnm irATy kStmts noneExit)

partial def lowerSeqRightWith (h : DoHooks) (dm : DoMonad) (jp : Option JpTarget)
    (aTy ma mbThunk : Expr) (dest : Dest) : FnM (List Stmt) := do
  let maN ← h.normHead ma
  if let some evExpr := unwrapThrow? dm maN then
    let (pre, ev) ← h.lowerVal evExpr
    return pre ++ deliver dest (.prim "except_error" [ev])
  if isOptionNone dm maN then
    return deliver dest (.prim "option_none" [])
  let mb := match mbThunk.consumeMData with
    | .lam _ _ b _ => (b.instantiate1 (.const ``Unit.unit [])).headBeta
    | _ => (mkApp mbThunk (.const ``Unit.unit [])).headBeta
  let irATy ← ty aTy
  if let some vExpr := unwrapPure? dm maN then
    let (pre, vE) ← h.lowerVal vExpr
    let xnm ← fresh `_u (isTemp := true)
    let kStmts ← lowerDoExpr h dm jp mb dest
    return pre ++ (.let_ xnm irATy vE :: kStmts)
  let xnm ← fresh `_u (isTemp := true)
  let kStmts ← lowerDoExpr h dm jp mb dest
  match dm with
  | .id => lowerDoExpr h dm none maN (.bind xnm irATy kStmts)
  | .except errTy =>
    let errExit (ev : Leanto.IR.Expr) := deliver dest (.prim "except_error" [ev])
    lowerDoExpr h dm none maN (.bindExcept xnm irATy errTy kStmts errExit)
  | .option =>
    let noneExit := deliver dest (.prim "option_none" [])
    lowerDoExpr h dm none maN (.bindOption xnm irATy kStmts noneExit)

/-- Lower `Bind.bind` in `Id` or `Except`. -/
partial def lowerBind (h : DoHooks) (dm : DoMonad) (aTy : Expr) (ma cont : Expr) (dest : Dest) :
    FnM (List Stmt) :=
  lowerBindWith h dm none aTy ma cont dest

/-- Lower `SeqRight.seqRight` (`a *> b`) in `Id` or `Except`. -/
partial def lowerSeqRight (h : DoHooks) (dm : DoMonad) (aTy : Expr) (ma mbThunk : Expr) (dest : Dest) :
    FnM (List Stmt) :=
  lowerSeqRightWith h dm none aTy ma mbThunk dest

/-- Lower `ForIn.forIn` (and `ForIn'.forIn'`) over `Array`, `List`, or `Nat`
ranges (`Std.Legacy.Range`, `Std.Rco`, `Std.Rcc`, …) in `Id` or `Except` into a
`Stmt.loop`. -/
partial def lowerForIn (h : DoHooks) (dm : DoMonad) (elemTyExpr stTyExpr xsExpr initExpr bodyExpr : Expr)
    (dest : Dest) : FnM (List Stmt) := do
  let elemTy ← ty elemTyExpr
  let stTy ← ty stTyExpr
  let coll ← classifyCollection h xsExpr elemTy
  let (preInit, initV) ← h.lowerVal initExpr
  withForInBody elemTyExpr stTyExpr bodyExpr fun elemNm stNm elemX stX stepBody => do
    let idxVar ← fresh `_i
    let stVar ← fresh stNm
    let elemVar ← bindVar elemX.fvarId! elemNm elemTy
    modify fun s => { s with names := s.names.insert stX.fvarId! stVar, tys := s.tys.insert stX.fvarId! stTy }
    -- Lower collection setup before the loop
    let (preColl, collInits, doneCond, bindElemAndStep, extraTys) :
        List Stmt × List Stmt × Leanto.IR.Expr × List Stmt × List (String × Ty) ← match coll with
      | .seq xsTy xsN =>
        let (preXs, xsV) ← h.lowerVal xsN
        let (xsBind, xsName, xsExtra) ← match xsV with
          | .var v => pure ([], v, [(v, xsTy)])
          | _ =>
            let xv ← fresh `_xs (isTemp := false)
            pure ([Stmt.let_ xv xsTy xsV], xv, [])
        let inits := xsBind ++ [
          .var_ idxVar .index (.prim "index_zero" []),
          .var_ stVar stTy initV
        ]
        let done := .prim "list_done" [.var xsName, .var idxVar]
        let step := [
          .let_ elemVar elemTy (.prim "list_at" [.var xsName, .var idxVar]),
          .assign [(idxVar, .prim "index_add" [.var idxVar, .lit (.nat 1)])]
        ]
        pure (preXs, inits, done, step, xsExtra)
      | .range startExpr stopExpr stepExpr inclusive stepAlwaysPos =>
        let (preStart, startV) ← h.lowerVal startExpr
        let (preStop, stopV) ← h.lowerVal stopExpr
        let (preStep, stepV) ← h.lowerVal stepExpr
        let varNat (e : Leanto.IR.Expr) : List (String × Ty) := match e with | .var v => [(v, .nat)] | _ => []
        let (stopBind, stopE) ← match stopV with
          | .var _ | .lit _ => pure ([], stopV)
          | _ =>
            let sv ← fresh `_stop (isTemp := false)
            pure ([Stmt.let_ sv .nat stopV], Leanto.IR.Expr.var sv)
        let (stepBind, stepE) ← match stepV with
          | .var _ | .lit _ => pure ([], stepV)
          | _ =>
            let sv ← fresh `_step (isTemp := false)
            pure ([Stmt.let_ sv .nat stepV], Leanto.IR.Expr.var sv)
        let isPosLit := stepAlwaysPos || match stepV with
          | .lit (.nat k) => k > 0
          | _ => false
        let cmp := if inclusive then "nat_lt" else "nat_le"
        let boundCond := Leanto.IR.Expr.prim cmp [stopE, .var idxVar]
        let done := if isPosLit then boundCond
          else .prim "bool_or" [.prim "nat_eq" [stepE, .lit (.nat 0)], boundCond]
        let inits := stopBind ++ stepBind ++ [
          .var_ idxVar .nat startV,
          .var_ stVar stTy initV
        ]
        let step := [
          .let_ elemVar .nat (.var idxVar),
          .assign [(idxVar, .prim "nat_add" [.var idxVar, stepE])]
        ]
        pure (preStart ++ preStop ++ preStep, inits, done, step, varNat startV ++ varNat stopV ++ varNat stepV)
      | .rangeStruct rangeExpr =>
        let (preR, rV) ← h.lowerVal rangeExpr
        let rTy := Ty.named ``Std.Legacy.Range []
        let (rBind, rE, rExtra) ← match rV with
          | .var v => pure ([], rV, [(v, rTy)])
          | _ =>
            let rv ← fresh `_range (isTemp := false)
            pure ([Stmt.let_ rv rTy rV], Leanto.IR.Expr.var rv, [])
        let stopVar ← fresh `_stop (isTemp := false)
        let stepVar ← fresh `_step (isTemp := false)
        let inits := rBind ++ [
          .let_ stopVar .nat (.field rE "stop"),
          .let_ stepVar .nat (.field rE "step"),
          .var_ idxVar .nat (.field rE "start"),
          .var_ stVar stTy initV
        ]
        let done := .prim "bool_or" [
          .prim "nat_eq" [.var stepVar, .lit (.nat 0)],
          .prim "nat_le" [.var stopVar, .var idxVar]
        ]
        let step := [
          .let_ elemVar .nat (.var idxVar),
          .assign [(idxVar, .prim "nat_add" [.var idxVar, .var stepVar])]
        ]
        pure (preR, inits, done, step, rExtra)
      | .prangeStruct rangeExpr hasLower lowerOpen inclusive =>
        let (preR, rV) ← h.lowerVal rangeExpr
        let rTy ← tyOfExpr rangeExpr
        let (rBind, rE, rExtra) ← match rV with
          | .var v => pure ([], rV, [(v, rTy)])
          | _ =>
            let rv ← fresh `_range (isTemp := false)
            pure ([Stmt.let_ rv rTy rV], Leanto.IR.Expr.var rv, [])
        let stopVar ← fresh `_stop (isTemp := false)
        let startE : Leanto.IR.Expr :=
          if !hasLower then .lit (.nat 0)
          else if lowerOpen then .prim "nat_add" [.field rE "lower", .lit (.nat 1)]
          else .field rE "lower"
        let inits := rBind ++ [
          .let_ stopVar .nat (.field rE "upper"),
          .var_ idxVar .nat startE,
          .var_ stVar stTy initV
        ]
        let cmp := if inclusive then "nat_lt" else "nat_le"
        let done := .prim cmp [.var stopVar, .var idxVar]
        let step := [
          .let_ elemVar .nat (.var idxVar),
          .assign [(idxVar, .prim "nat_add" [.var idxVar, .lit (.nat 1)])]
        ]
        pure (preR, inits, done, step, rExtra)
    let tempsNow := (← get).temps
    let simplifyKnownOptMatch (optVal : Leanto.IR.Expr) (innerTy : Ty) (arms : List Arm)
        (d : Option (List Stmt)) : Option (List Stmt) :=
      match optVal with
      | .prim "option_some" [v] | .prim "option_some_boxed" [v] =>
        match arms.find? (fun | .mk "some" _ _ => true | _ => false) with
        | some (.mk _ bs ab) =>
          match bs.lookup "val" with
          | some bn => some (.let_ bn innerTy v :: ab)
          | none => some ab
        | none => d
      | .prim "option_none" [] =>
        match arms.find? (fun | .mk "none" _ _ => true | _ => false) with
        | some (.mk _ _ ab) => some ab
        | none => d
      | _ => none
    let simplifyKnownExit (n : String) (val : Leanto.IR.Expr) (k : List Stmt) : Option (List Stmt) :=
      let k := Leanto.IR.dropDead k
      let notFree (x : String) (arms : List Arm) (d : Option (List Stmt)) : Bool :=
        !arms.any (fun arm => match arm with
          | .mk _ bs ab =>
            let bnd := bs.foldl (fun s (_, l) => s.insert l) {}
            (freeVarsBlock bnd {} ab).contains x) &&
        !(d.map (fun db => (freeVarsBlock {} {} db).contains x)).getD false
      match val, k with
      | .prim "prod_mk" [a, _], [.match_ (.prim "prod_fst" [.var n']) (.option innerTy) arms d] =>
        if n' == n && notFree n arms d then simplifyKnownOptMatch a innerTy arms d else none
      | .prim "prod_mk" [a, _], [.let_ f _ (.prim "prod_fst" [.var n']), .match_ (.var f') (.option innerTy) arms d] =>
        if n' == n && f' == f && notFree n arms d && notFree f arms d then
          simplifyKnownOptMatch a innerTy arms d
        else none
      | _, [.match_ (.var n') (.option innerTy) arms d] =>
        if n' == n && notFree n arms d then simplifyKnownOptMatch val innerTy arms d else none
      | _, _ => none
    let cleanBindExit (n : String) (t : Ty) (k : List Stmt) (val : Leanto.IR.Expr) : List Stmt :=
      let k' := Leanto.IR.inlineTemps tempsNow k
      if let some simplified := simplifyKnownExit n val k' then
        simplified
      else match k' with
      | [.return_ (.var n')] => if n == n' then [.return_ val] else .let_ n t val :: k'
      | [.return_ (.prim "except_ok" [.var n'])] =>
        if n == n' then [.return_ (.prim "except_ok" [val])] else .let_ n t val :: k'
      | _ =>
        match val with
        | .var _ =>
          if tempsNow.contains n then
            Leanto.IR.substBlock {} (({} : Std.HashMap String Leanto.IR.Expr).insert n val) k'
          else .let_ n t val :: k'
        | _ => .let_ n t val :: k'
    let someOp := if stTy.nullable then "option_some_boxed" else "option_some"
    let finishLoop (finalExpr : Leanto.IR.Expr) : List Stmt :=
      match dm, dest with
      | .id, .bind n t k => cleanBindExit n t k finalExpr
      | .except _, .bindExcept n okTy _ k _ => cleanBindExit n okTy k finalExpr
      | .option, .bindOption n valTy k _ => cleanBindExit n valTy k finalExpr
      | .id, _ => deliver dest finalExpr
      | .except _, _ => deliver dest (.prim "except_ok" [finalExpr])
      | .option, _ => deliver dest (.prim someOp [finalExpr])
    let errLoop (ev : Leanto.IR.Expr) : List Stmt :=
      match dm with
      | .option => deliver dest (.prim "option_none" [])
      | _ => deliver dest (.prim "except_error" [ev])
    -- Inline the loop directly only when every exit of `dest` returns (never
    -- falls through or continues an outer loop), and avoid duplicating a large
    -- continuation (such as a second loop) across multiple `break` exits.
    let hasEarlyDone := exprMentionsDone stepBody
    let canInline : Bool := match dest with
      | .ret => true
      | .bind _ _ k | .assign _ k =>
        alwaysReturns k && !(hasEarlyDone && hasLoopStmt k)
      | .bindExcept _ _ _ k errExit =>
        alwaysReturns k && alwaysReturns (errExit (.var "_e")) && !(hasEarlyDone && hasLoopStmt k)
      | .bindOption _ _ k noneExit =>
        alwaysReturns k && alwaysReturns noneExit && !(hasEarlyDone && hasLoopStmt k)
    let mkLoopBody (onDone onErr : Leanto.IR.Expr → List Stmt) : FnM (List Stmt) := do
      let stepStmts ← lowerForInStep h dm stTy stVar none stepBody onDone onErr
      return [.if_ doneCond (onDone (.var stVar)) []] ++ bindElemAndStep ++ stepStmts
    -- In `noLoop` (`plain`) mode for `Leanto.Machine`, outline a loop-free tail-recursive
    -- helper for `.seq` loops so mutually recursive functions with `for` loops (e.g.
    -- `Fixtures.Trees.Value.sum`) can be transformed into stack-safe state machines.
    if (← read).noLoop then
      if let .seq xsTy xsN := coll then
        let (preXs, xsV) ← h.lowerVal xsN
        let xsParam ← fresh `_xs (isTemp := false)
        let nextIdx ← fresh `_iNext (isTemp := false)
        let loopFnRet := match dm with | .id => stTy | .except e => .except e stTy | .option => .option stTy
        let onDoneR (f : Leanto.IR.Expr) : List Stmt :=
          [.return_ (match dm with | .id => f | .except _ => .prim "except_ok" [f] | .option => .prim someOp [f])]
        let onErrR (e : Leanto.IR.Expr) : List Stmt :=
          [.return_ (match dm with | .option => .prim "option_none" [] | _ => .prim "except_error" [e])]
        let stepStmts ← lowerForInStep h dm stTy stVar none stepBody onDoneR onErrR
        let fnSt ← get
        let mut nameTys : Std.HashMap String Ty := fnSt.names.fold (init := {}) fun m id nm =>
          match fnSt.tys[id]? with | some t => m.insert nm t | none => m
        for (v, t) in extraTys do
          if !nameTys.contains v then nameTys := nameTys.insert v t
        if let .var v := initV then
          if !nameTys.contains v then nameTys := nameTys.insert v stTy
        let bound0 : Std.HashSet String :=
          Std.HashSet.ofList [xsParam, idxVar, stVar, elemVar, nextIdx]
        let extraFvs := (freeVarsBlock bound0 {} stepStmts).toList.toArray.qsort (· < ·) |>.toList
        let mut extraParams : List (String × Ty) := []
        let mut allTyped := true
        for v in extraFvs do
          match nameTys[v]? with
          | some t => extraParams := extraParams ++ [(v, t)]
          | none => allTyped := false
        let helperParams : List (String × Ty) :=
          [(xsParam, xsTy), (idxVar, .index), (stVar, stTy)] ++ extraParams
        let sigTyVars := helperParams.foldl (fun a (_, t) => collectTyVarsTy a t)
          (collectTyVarsTy {} loopFnRet)
        let self := (← read).self
        let helperName ← freshHelperName self
        let mkRecCall (nextSt : Leanto.IR.Expr) : Leanto.IR.Expr :=
          .call helperName ([.var xsParam, .var nextIdx, nextSt] ++ extraParams.map fun (v, _) => .var v)
        if allTyped then
          if let some recStep := yieldToTailCall stVar mkRecCall stepStmts then
            let rawRecBody : List Stmt := [
              .if_ (.prim "list_done" [.var xsParam, .var idxVar]) (onDoneR (.var stVar)) (
                [ .let_ elemVar elemTy (.prim "list_at" [.var xsParam, .var idxVar]),
                  .let_ nextIdx .index (.prim "index_add" [.var idxVar, .lit (.nat 1)]) ] ++ recStep
              )
            ]
            let recBody := Leanto.IR.inlineTemps fnSt.temps
              (Leanto.IR.simpBool (Leanto.IR.inlineTemps fnSt.temps rawRecBody))
            let recBody := Leanto.IR.dropDead (Leanto.IR.mapExprs Leanto.IR.dropUnitStoresE recBody)
            let bodyTyVars := collectTyVarsBlock sigTyVars recBody
            if bodyTyVars.toList.all sigTyVars.contains then
              let tps := sigTyVars.toList.toArray.qsort (· < ·) |>.toList
              let helperFn : Leanto.IR.FnDecl := {
                name := helperName
                typeParams := tps
                params := helperParams
                ret := loopFnRet
                body := recBody
                source := ← sourceLoc? self
                exported := false
              }
              let helperTys := collectDoStmtTys (helperParams.foldl (fun m (n, t) => m.insert n t) nameTys) recBody
              modifyThe State fun s => { s with
                fnSeen := s.fnSeen.insert helperName
                fns := s.fns.push helperFn
                plain := s.plain.insert helperName (recBody, helperTys)
              }
              let callExpr := Leanto.IR.Expr.call helperName
                ([xsV, .prim "index_zero" [], initV] ++ extraParams.map fun (v, _) => .var v)
              return preXs ++ preInit ++ deliver dest callExpr
    if !canInline then
      let loopFnRet := match dm with | .id => stTy | .except e => .except e stTy | .option => .option stTy
      let innerStmts ← mkLoopBody
        (fun f => [.return_ (match dm with | .id => f | .except _ => .prim "except_ok" [f] | .option => .prim someOp [f])])
        (fun e => [.return_ (match dm with | .option => .prim "option_none" [] | _ => .prim "except_error" [e])])
      let rawLoopBody := collInits ++ [.loop innerStmts]
      let fnSt ← get
      let helperBody := Leanto.IR.inlineTemps fnSt.temps
        (Leanto.IR.simpBool (Leanto.IR.inlineTemps fnSt.temps rawLoopBody))
      let helperBody := Leanto.IR.dropDead (Leanto.IR.mapExprs Leanto.IR.dropUnitStoresE helperBody)
      -- Reuse `initV` parameter directly as the loop accumulator when it is not read
      -- elsewhere in the helper body: lets `InPlace.builderParam?` turn nested `for`
      -- loops (`revFlatLoop`) into O(n) shared builders instead of O(n²).
      let helperBody := match initV with
        | .var accParam =>
          let withoutInit := helperBody.filter fun
            | .var_ n _ (.var v) => !(n == stVar && v == accParam)
            | _ => true
          if withoutInit.length + 1 == helperBody.length && !(freeVarsBlock {} {} withoutInit).contains accParam then
            Leanto.IR.renameBlock (fun x => if x == stVar then accParam else x) withoutInit
          else helperBody
        | _ => helperBody
      -- Build variable → IR type map from current function state
      let mut nameTys : Std.HashMap String Ty := fnSt.names.fold (init := {}) fun m id nm =>
        match fnSt.tys[id]? with | some t => m.insert nm t | none => m
      for (v, t) in extraTys do
        if !nameTys.contains v then nameTys := nameTys.insert v t
      if let .var v := initV then
        if !nameTys.contains v then nameTys := nameTys.insert v stTy
      let fvs := (freeVarsBlock {} {} helperBody).toList.toArray.qsort (· < ·) |>.toList
      let mut helperParams : List (String × Ty) := []
      let mut allTyped := true
      for v in fvs do
        match nameTys[v]? with
        | some t => helperParams := helperParams ++ [(v, t)]
        | none => allTyped := false
      let sigTyVars := helperParams.foldl (fun a (_, t) => collectTyVarsTy a t)
        (collectTyVarsTy {} loopFnRet)
      let bodyTyVars := collectTyVarsBlock sigTyVars helperBody
      let allTyVarsInSig := bodyTyVars.toList.all sigTyVars.contains
      if allTyped && allTyVarsInSig then
        let tps := sigTyVars.toList.toArray.qsort (· < ·) |>.toList
        let self := (← read).self
        let helperName ← freshHelperName self
        let helperFn : Leanto.IR.FnDecl := {
          name := helperName
          typeParams := tps
          params := helperParams
          ret := loopFnRet
          body := helperBody
          source := ← sourceLoc? self
          exported := false
        }
        modifyThe State fun s => { s with fnSeen := s.fnSeen.insert helperName, fns := s.fns.push helperFn }
        return preColl ++ preInit ++
          deliver dest (.call helperName (helperParams.map fun (v, _) => .var v))
      -- Fallback if an untyped synthetic temp or body-only type var was captured
      let fnVar ← fresh `_run (isTemp := false)
      let lam := Leanto.IR.Expr.lambda [] loopFnRet helperBody
      return preColl ++ preInit ++ [.let_ fnVar (.fn [] loopFnRet) lam] ++
        deliver dest (.apply (.var fnVar) [])
    let bodyStmts ← mkLoopBody finishLoop errLoop
    return preColl ++ preInit ++ collInits ++ [.loop bodyStmts]

/-- Alias for `lowerForIn` (handles `ForIn'.forIn'` automatically). -/
partial def lowerForIn' (h : DoHooks) (dm : DoMonad) (elemTyExpr stTyExpr xsExpr initExpr bodyExpr : Expr)
    (dest : Dest) : FnM (List Stmt) :=
  lowerForIn h dm elemTyExpr stTyExpr xsExpr initExpr bodyExpr dest

partial def lowerForInStep (h : DoHooks) (dm : DoMonad) (stTy : Ty) (stVar : String)
    (jp : Option JpTarget) (e : Expr)
    (onDone : Leanto.IR.Expr → List Stmt) (onErr : Leanto.IR.Expr → List Stmt) : FnM (List Stmt) := do
  let e ← h.normHead e
  -- Fall-through call to active `__do_jp`
  if let some jt := jp then
    if e.getAppFn == .fvar jt.fvar && e.getAppNumArgs == jt.arity then
      return ← lowerJpJump h jt e.getAppArgs
  -- `let` / `have` bindings
  if let .letE nm t v body _ := e then
    return ← lowerStepLet h dm stTy stVar jp nm t v body onDone onErr
  if let .app (.lam nm t body _) v := e then
    return ← lowerStepLet h dm stTy stVar jp nm t v body onDone onErr
  if e.getAppFn.isLambda && e.getAppNumArgs > 0 then
    return ← lowerForInStep h dm stTy stVar jp e.headBeta onDone onErr
  if let some unfolded ← h.unfoldMatcher? e then
    return ← lowerForInStep h dm stTy stVar jp unfolded onDone onErr
  let fn := e.getAppFn
  let args := e.getAppArgs
  if let some c := fn.constName? then
    if c == ``False.elim || c == ``False.rec || c == ``Empty.elim || c == ``absurd ||
       c.getString!.endsWith "noConfusion" then
      return [.unreachable_]
    if c == ``ite && args.size == 5 then
      let (pre, cond) ← h.lowerVal args[2]!
      let tS ← lowerForInStep h dm stTy stVar jp args[3]! onDone onErr
      let fS ← lowerForInStep h dm stTy stVar jp args[4]! onDone onErr
      return pre ++ [.if_ cond tS fS]
    if c == ``dite && args.size == 5 then
      let (pre, cond) ← h.lowerVal args[2]!
      let tS ← lambdaTelescope args[3]! fun _ b => lowerForInStep h dm stTy stVar jp b onDone onErr
      let fS ← lambdaTelescope args[4]! fun _ b => lowerForInStep h dm stTy stVar jp b onDone onErr
      return pre ++ [.if_ cond tS fS]
    if c == ``cond && args.size == 4 then
      let (pre, cond) ← h.lowerVal args[1]!
      let tS ← lowerForInStep h dm stTy stVar jp args[2]! onDone onErr
      let fS ← lowerForInStep h dm stTy stVar jp args[3]! onDone onErr
      return pre ++ [.if_ cond tS fS]
    -- Direct `throw` / `Except.error` / `Option.none` inside a branch or match arm
    if let some evExpr := unwrapThrow? dm e then
      let (pre, ev) ← h.lowerVal evExpr
      return pre ++ onErr ev
    if isOptionNone dm e then
      return onErr (.lit .unit)
    -- `pure (ForInStep.yield/done v)` or `Except.ok (ForInStep.yield/done v)`
    if let some innerExpr := unwrapPure? dm e then
      let inner ← h.normHead innerExpr
      if inner.isAppOf ``ForInStep.yield && inner.getAppNumArgs == 2 then
        let (pre, v) ← h.lowerVal inner.getAppArgs[1]!
        return pre ++ [.assign [(stVar, v)], .continue_]
      if inner.isAppOf ``ForInStep.done && inner.getAppNumArgs == 2 then
        let (pre, v) ← h.lowerVal inner.getAppArgs[1]!
        return pre ++ onDone v
    -- Bare `ForInStep.yield` / `ForInStep.done` in `Id`
    if dm == .id && c == ``ForInStep.yield && args.size == 2 then
      let (pre, v) ← h.lowerVal args[1]!
      return pre ++ [.assign [(stVar, v)], .continue_]
    if dm == .id && c == ``ForInStep.done && args.size == 2 then
      let (pre, v) ← h.lowerVal args[1]!
      return pre ++ onDone v
    -- `Bind.bind` inside a loop step
    if c == ``Bind.bind && args.size == 6 then
      let ma ← h.normHead args[4]!
      let cont := args[5]!
      if let some evExpr := unwrapThrow? dm ma then
        let (pre, ev) ← h.lowerVal evExpr
        return pre ++ onErr ev
      if isOptionNone dm ma then
        return onErr (.lit .unit)
      let (xNm, mkK) : Name × (Expr → Expr) := match cont.consumeMData with
        | .lam nm _ b _ => (nm, fun x => b.instantiate1 x)
        | _ => (`v, fun x => mkApp cont x)
      let irATy ← ty args[2]!
      if let some vExpr := unwrapPure? dm ma then
        let (pre, vE) ← h.lowerVal vExpr
        let markTemp := isTempBinder xNm || (vE matches .var _)
        return ← withLocalDeclD xNm args[2]! fun x => do
          let xnm ← bindVar x.fvarId! xNm irATy (isTemp := markTemp)
          let rest ← lowerForInStep h dm stTy stVar jp (mkK x) onDone onErr
          return pre ++ (.let_ xnm irATy vE :: rest)
      let maDm := (← detectMonad args[0]!).getD dm
      return ← withLocalDeclD xNm args[2]! fun x => do
        let xnm ← bindVar x.fvarId! xNm irATy (isTemp := isTempBinder xNm)
        let rest ← lowerForInStep h dm stTy stVar jp (mkK x) onDone onErr
        match maDm with
        | .id => lowerDoExpr h maDm none ma (.bind xnm irATy rest)
        | .except errTy => lowerDoExpr h maDm none ma (.bindExcept xnm irATy errTy rest onErr)
        | .option => lowerDoExpr h maDm none ma (.bindOption xnm irATy rest (onErr (.lit .unit)))
    -- `SeqRight.seqRight` (`a *> b`) inside a loop step
    if c == ``SeqRight.seqRight && args.size == 6 then
      let ma ← h.normHead args[4]!
      if let some evExpr := unwrapThrow? dm ma then
        let (pre, ev) ← h.lowerVal evExpr
        return pre ++ onErr ev
      if isOptionNone dm ma then
        return onErr (.lit .unit)
      let mb := match args[5]!.consumeMData with
        | .lam _ _ b _ => (b.instantiate1 (.const ``Unit.unit [])).headBeta
        | _ => (mkApp args[5]! (.const ``Unit.unit [])).headBeta
      let irATy ← ty args[2]!
      if let some vExpr := unwrapPure? dm ma then
        let (pre, vE) ← h.lowerVal vExpr
        let xnm ← fresh `_u (isTemp := true)
        let rest ← lowerForInStep h dm stTy stVar jp mb onDone onErr
        return pre ++ (.let_ xnm irATy vE :: rest)
      let maDm := (← detectMonad args[0]!).getD dm
      let xnm ← fresh `_u (isTemp := true)
      let rest ← lowerForInStep h dm stTy stVar jp mb onDone onErr
      match maDm with
      | .id => return ← lowerDoExpr h maDm none ma (.bind xnm irATy rest)
      | .except errTy => return ← lowerDoExpr h maDm none ma (.bindExcept xnm irATy errTy rest onErr)
      | .option => return ← lowerDoExpr h maDm none ma (.bindOption xnm irATy rest (onErr (.lit .unit)))
    -- `T.casesOn` / non-recursive `T.rec` (from `match` inside loop bodies)
    let env ← getEnv
    if Lean.isCasesOnRecursor env c || isRecursorFn env c then
      return ← lowerCasesOnWith h c args (lowerForInStep h dm stTy stVar jp · onDone onErr)
  throwError "unsupported expression inside `forIn` body: `{← ppExpr e}`"

/-- Lower a `let` / `have` inside a `forIn` step body. -/
partial def lowerStepLet (h : DoHooks) (dm : DoMonad) (stTy : Ty) (stVar : String)
    (jp : Option JpTarget) (nm : Name) (t v body : Expr)
    (onDone : Leanto.IR.Expr → List Stmt) (onErr : Leanto.IR.Expr → List Stmt) : FnM (List Stmt) := do
  if ← isErasedTy t then
    return ← lowerForInStep h dm stTy stVar jp (body.instantiate1 v) onDone onErr
  if isDoJpName nm then
    return ← lowerDoJp jp nm t v body (fun j e => lowerForInStep h dm stTy stVar j e onDone onErr)
  let irT ← ty t
  let vN ← h.normHead v
  if ← isControlFlowRhs vN then
    let rhsDm := match irT with | .except errTy _ => DoMonad.except errTy | .option _ => .option | _ => .id
    return ← withLocalDeclD nm t fun x => do
      let vnm ← bindVar x.fvarId! nm irT (isTemp := isTempBinder nm)
      let rhsStmts ← lowerDoExpr h rhsDm none vN (.assign vnm [])
      let rest ← lowerForInStep h dm stTy stVar jp (body.instantiate1 x) onDone onErr
      return .declare vnm irT :: rhsStmts ++ rest
  let (pre, vE) ← h.lowerVal vN
  let markTemp := isTempBinder nm || (vE matches .var _) || isDirectUseBVar0 jp body
  withLocalDeclD nm t fun x => do
    let vnm ← bindVar x.fvarId! nm irT (isTemp := markTemp)
    let rest ← lowerForInStep h dm stTy stVar jp (body.instantiate1 x) onDone onErr
    return pre ++ (.let_ vnm irT vE :: rest)

end

end Leanto.Lower
