import Leanto.MetaLower.Basic

/-!
# MetaLower: `do`-blocks (`Id`, `Except`, `ForIn`)

Lowers `Bind.bind` and `ForIn.forIn` directly from kernel `Expr` into clean
Core IR loops — eliminating the `stored` LCNF fallback.
-/

namespace Leanto.MetaLower

open Lean Meta
open Leanto.IR (Ty Stmt)

/-- Callbacks into `Expr.lean` so `Do.lean` has zero circular imports. -/
structure DoHooks where
  normHead : Expr → FnM Expr
  unfoldMatcher? : Expr → MetaM (Option Expr)
  lowerVal : Expr → FnM (List Stmt × Leanto.IR.Expr)
  lowerTo : Expr → Dest → FnM (List Stmt)

/-- Lower `Bind.bind` in `Id` or `Except`. -/
def lowerBind (h : DoHooks) (dm : DoMonad) (aTy : Expr) (ma cont : Expr) (dest : Dest) :
    FnM (List Stmt) := do
  let irATy ← ty aTy
  let (xName, bodyFn) : Name × (Expr → Expr) := match cont.consumeMData with
    | .lam nm _ b _ => (nm, fun x => b.instantiate1 x)
    | _ => (`v, fun x => mkApp cont x)
  withLocalDeclD xName aTy fun x => do
    let xnm ← bindVar x.fvarId! xName irATy (isTemp := isTempBinder xName)
    let kStmts ← h.lowerTo (bodyFn x) dest
    match dm with
    | .id => h.lowerTo ma (.bind xnm irATy kStmts)
    | .except errTy =>
      let errExit (ev : Leanto.IR.Expr) := deliver dest (.prim "except_error" [ev])
      h.lowerTo ma (.bindExcept xnm irATy errTy kStmts errExit)

mutual

/-- Lower `ForIn.forIn` over `Array`/`List` in `Id` or `Except` into a `Stmt.loop`. -/
partial def lowerForIn (h : DoHooks) (dm : DoMonad) (elemTyExpr stTyExpr xsExpr initExpr bodyExpr : Expr)
    (dest : Dest) : FnM (List Stmt) := do
  let (preXs, xsV) ← h.lowerVal xsExpr
  let (preInit, initV) ← h.lowerVal initExpr
  let elemTy ← ty elemTyExpr
  let stTy ← ty stTyExpr
  let (elemNm, stNm, mkStep) : Name × Name × (Expr → Expr → Expr) := match bodyExpr.consumeMData with
    | .lam n1 _ (.lam n2 _ b _) _ => (n1, n2, fun e s => (b.instantiate1 s).instantiate1 e)
    | _ => (`x, `s, fun e s => mkApp2 bodyExpr e s)
  let idxVar ← fresh `_i
  let stVar ← fresh stNm
  let xsVar ← fresh `_xs (isTemp := true)
  withLocalDeclD elemNm elemTyExpr fun elemX =>
    withLocalDeclD stNm stTyExpr fun stX => do
      let elemVar ← bindVar elemX.fvarId! elemNm elemTy
      modify fun s => { s with names := s.names.insert stX.fvarId! stVar, tys := s.tys.insert stX.fvarId! stTy }
      let stepBody := mkStep elemX stX
      let finishLoop (finalExpr : Leanto.IR.Expr) : List Stmt :=
        match dm with
        | .id => deliver dest finalExpr
        | .except _ => deliver dest (.prim "except_ok" [finalExpr])
      let canInline : Bool := match dest with
        | .ret => true
        | .bind _ _ k | .assign _ k | .bindExcept _ _ _ k _ =>
          !k.isEmpty && (k.getLast? matches some (.return_ _) | some (.if_ ..) | some (.match_ ..))
      if !canInline then
        let loopFnRet := match dm with | .id => stTy | .except e => .except e stTy
        let innerStmts ← lowerForInBody h dm elemTy stTy xsVar idxVar stVar elemVar stepBody
          (fun f => [.return_ (match dm with | .id => f | .except _ => .prim "except_ok" [f])])
          (fun e => [.return_ (.prim "except_error" [e])])
        let lam := Leanto.IR.Expr.lambda [] loopFnRet (
          [.let_ xsVar (.array elemTy) xsV, .var_ idxVar .index (.prim "index_zero" []),
           .var_ stVar stTy initV, .loop innerStmts])
        return preXs ++ preInit ++ deliver dest (.apply lam [])
      let bodyStmts ← lowerForInBody h dm elemTy stTy xsVar idxVar stVar elemVar stepBody
        finishLoop (fun e => deliver dest (.prim "except_error" [e]))
      return preXs ++ preInit ++ [
        .let_ xsVar (.array elemTy) xsV,
        .var_ idxVar .index (.prim "index_zero" []),
        .var_ stVar stTy initV,
        .loop bodyStmts
      ]

partial def lowerForInBody (h : DoHooks) (dm : DoMonad) (elemTy stTy : Ty) (xsVar idxVar stVar elemVar : String)
    (stepBody : Expr) (onDone : Leanto.IR.Expr → List Stmt) (onErr : Leanto.IR.Expr → List Stmt) :
    FnM (List Stmt) := do
  let stepStmts ← lowerForInStep h dm stTy stVar stepBody onDone onErr
  return [
    .if_ (.prim "list_done" [.var xsVar, .var idxVar]) (onDone (.var stVar)) [],
    .let_ elemVar elemTy (.prim "list_at" [.var xsVar, .var idxVar]),
    .assign [(idxVar, .prim "index_add" [.var idxVar, .lit (.nat 1)])]
  ] ++ stepStmts

partial def lowerForInStep (h : DoHooks) (dm : DoMonad) (stTy : Ty) (stVar : String) (e : Expr)
    (onDone : Leanto.IR.Expr → List Stmt) (onErr : Leanto.IR.Expr → List Stmt) : FnM (List Stmt) := do
  let e ← h.normHead e
  if let .letE nm t v body _ := e then
    if (← isProp t) || (← whnfR t).isSort then
      return ← lowerForInStep h dm stTy stVar (body.instantiate1 v) onDone onErr
    if nm.eraseMacroScopes == `__do_jp then
      return ← lowerForInStep h dm stTy stVar (body.instantiate1 v).headBeta onDone onErr
    let irT ← ty t
    let (pre, vE) ← h.lowerVal v
    return ← withLocalDeclD nm t fun x => do
      let vnm ← bindVar x.fvarId! nm irT (isTemp := isTempBinder nm)
      let rest ← lowerForInStep h dm stTy stVar (body.instantiate1 x) onDone onErr
      return pre ++ (.let_ vnm irT vE :: rest)
  if let .app (.lam nm t body _) v := e then
    if (← isProp t) || (← whnfR t).isSort then
      return ← lowerForInStep h dm stTy stVar (body.instantiate1 v) onDone onErr
    if nm.eraseMacroScopes == `__do_jp then
      return ← lowerForInStep h dm stTy stVar (body.instantiate1 v).headBeta onDone onErr
    let irT ← ty t
    let (pre, vE) ← h.lowerVal v
    return ← withLocalDeclD nm t fun x => do
      let vnm ← bindVar x.fvarId! nm irT (isTemp := isTempBinder nm)
      let rest ← lowerForInStep h dm stTy stVar (body.instantiate1 x) onDone onErr
      return pre ++ (.let_ vnm irT vE :: rest)
  if e.getAppFn.isLambda && e.getAppNumArgs > 0 then
    return ← lowerForInStep h dm stTy stVar e.headBeta onDone onErr
  if let some unfolded ← h.unfoldMatcher? e then
    return ← lowerForInStep h dm stTy stVar unfolded onDone onErr
  let fn := e.getAppFn
  let args := e.getAppArgs
  if let some c := fn.constName? then
    if c == ``ite && args.size == 5 then
      let (pre, cond) ← h.lowerVal args[2]!
      let tS ← lowerForInStep h dm stTy stVar args[3]! onDone onErr
      let fS ← lowerForInStep h dm stTy stVar args[4]! onDone onErr
      return pre ++ [.if_ cond tS fS]
    if c == ``dite && args.size == 5 then
      let (pre, cond) ← h.lowerVal args[2]!
      let tS ← lambdaTelescope args[3]! fun _ b => lowerForInStep h dm stTy stVar b onDone onErr
      let fS ← lambdaTelescope args[4]! fun _ b => lowerForInStep h dm stTy stVar b onDone onErr
      return pre ++ [.if_ cond tS fS]
    if c == ``Pure.pure && args.size == 4 then
      let inner ← h.normHead args[3]!
      if inner.isAppOf ``ForInStep.yield then
        let (pre, v) ← h.lowerVal inner.getAppArgs.back!
        return pre ++ [.assign [(stVar, v)], .continue_]
      if inner.isAppOf ``ForInStep.done then
        let (pre, v) ← h.lowerVal inner.getAppArgs.back!
        return pre ++ onDone v
    if c == ``Bind.bind && args.size == 6 then
      let ma ← h.normHead args[4]!
      let cont := args[5]!
      if (ma.isAppOf ``MonadExcept.throw || ma.isAppOf ``MonadExceptOf.throw) && ma.getAppNumArgs >= 5 then
        let (pre, ev) ← h.lowerVal ma.getAppArgs.back!
        return pre ++ onErr ev
      let (xNm, mkK) : Name × (Expr → Expr) := match cont.consumeMData with
        | .lam nm _ b _ => (nm, fun x => b.instantiate1 x)
        | _ => (`v, fun x => mkApp cont x)
      let irATy ← ty args[2]!
      return ← withLocalDeclD xNm args[2]! fun x => do
        let xnm ← bindVar x.fvarId! xNm irATy (isTemp := isTempBinder xNm)
        let rest ← lowerForInStep h dm stTy stVar (mkK x) onDone onErr
        match dm with
        | .id => h.lowerTo ma (.bind xnm irATy rest)
        | .except errTy =>
          h.lowerTo ma (.bindExcept xnm irATy errTy rest onErr)
  throwError "unsupported expression inside `forIn` body: `{← ppExpr e}`"

end

end Leanto.MetaLower
