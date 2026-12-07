import Leanto.MetaLower.Basic
import Leanto.MetaLower.Prims
import Leanto.MetaLower.Do
import Leanto.IR.Simplify
import Leanto.Unrecurse
import Leanto.Machine

/-!
# MetaLower: expression and function lowering

Lowers Lean functions from public `Meta` equations (`getUnfoldEqnFor?`) and
kernel `Expr` into `Leanto.IR.FnDecl`, unfolding `match_1` / `_sparseCasesOn_*`
into `T.casesOn` / non-recursive `T.rec`.
-/

namespace Leanto.MetaLower

open Lean Meta
open Leanto.IR (Ty Lit Stmt Arm Field Ctor TypeDecl FnDecl SourceLoc)

def isErasedArg (e : Expr) : MetaM Bool := do
  if ← isProp e then return true
  let t ← inferType e
  if t.isSort then return true
  isProp t

def isRecursor (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.recInfo _) => true
  | _ => false

/-- Unfold a concrete typeclass projection (`HAdd.hAdd`, `BEq.beq`, `Max.max`, …)
until the head is a concrete implementation (`Nat.add`, `instBEqBallot.beq`, …). -/
partial def reduceClassApp (e : Expr) (fuel : Nat := 16) : MetaM Expr := do
  if fuel == 0 then return e
  let e := e.consumeMData
  if e.isAppOf ``OfNat.ofNat then return e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if let .proj s idx st := fn then
    let st' ← reduceClassApp st (fuel - 1)
    let stW ← whnfR st'
    if let some v ← reduceProj? (.proj s idx stW) then
      return ← reduceClassApp (mkAppN v args).headBeta (fuel - 1)
    return e
  let some c := fn.constName? | return e
  if (lookupPrim? c).isSome then return e
  if c == ``Bind.bind || c == ``Pure.pure || c == ``ForIn.forIn || c == ``ForIn'.forIn' ||
     c == ``MonadExcept.throw || c == ``MonadExceptOf.throw || c == ``SeqRight.seqRight ||
     c == ``SeqLeft.seqLeft || c == ``Functor.map || c == ``GetElem?.getElem? then
    return e
  let env ← getEnv
  let isClassProj := env.isProjectionFn c && match env.getProjectionFnInfo? c with
    | some info => isClass env info.ctorName.getPrefix
    | none => false
  let shouldUnfold := isClassProj || c == ``bne || c == ``Decidable.decide || c == ``decide ||
    c == ``GT.gt || c == ``GE.ge || c == ``Max.max || c == ``Min.min ||
    c == ``ToString.toString || c == ``EmptyCollection.emptyCollection ||
    c.getString!.startsWith "inst"
  if !shouldUnfold then return e
  if isClassProj then
    if let some info := env.getProjectionFnInfo? c then
      let some instArg := args[info.numParams]? | return e
      if instArg.hasFVar then return e
      if let some v ← unfoldDefinition? (mkAppN fn (args.take (info.numParams + 1))) then
        let reduced := (mkAppN v (args.drop (info.numParams + 1))).headBeta
        return ← reduceClassApp reduced (fuel - 1)
      return e
  if let some v ← unfoldDefinition? e then
    let v' := v.headBeta
    if v' != e then return ← reduceClassApp v' (fuel - 1)
  return e

/-- Unfold a `match_1` or `_sparseCasesOn_*` one step cleanly. -/
def unfoldMatcher? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if let some mapp ← matchMatcherApp? e then
    let mci ← getConstInfo mapp.matcherName
    if let some v := mci.value? then
      let val := v.instantiateLevelParams mci.levelParams e.getAppFn.constLevels!
      return some (mkAppN val e.getAppArgs).headBeta
  let some c := e.getAppFn.constName? | return none
  if c.getString!.startsWith "_sparseCasesOn" || c.getString!.startsWith "match_" then
    let ci ← getConstInfo c
    if let some v := ci.value? then
      let val := v.instantiateLevelParams ci.levelParams e.getAppFn.constLevels!
      return some (mkAppN val e.getAppArgs).headBeta
  return none

mutual

partial def normHead (e : Expr) (fuel : Nat := 16) : FnM Expr := do
  if fuel == 0 then return e
  let e := e.consumeMData
  if e.isAppOf ``Id.run && e.getAppNumArgs == 2 then return ← normHead e.getAppArgs[1]! (fuel - 1)
  if e.isAppOf ``id && e.getAppNumArgs == 2 then return ← normHead e.getAppArgs[1]! (fuel - 1)
  if e.isAppOf ``cast && e.getAppNumArgs == 4 then return ← normHead e.getAppArgs[3]! (fuel - 1)
  if e.isAppOf ``Eq.mp && e.getAppNumArgs == 4 then return ← normHead e.getAppArgs[3]! (fuel - 1)
  if e.isAppOf ``Eq.mpr && e.getAppNumArgs == 4 then return ← normHead e.getAppArgs[3]! (fuel - 1)
  if e.isAppOf ``Eq.rec && e.getAppNumArgs == 6 then return ← normHead e.getAppArgs[3]! (fuel - 1)
  if e.isAppOf ``Eq.ndrec && e.getAppNumArgs == 6 then return ← normHead e.getAppArgs[3]! (fuel - 1)
  if e.isAppOf ``Subtype.mk && e.getAppNumArgs == 4 then return ← normHead e.getAppArgs[2]! (fuel - 1)
  if e.isAppOf ``Subtype.val && e.getAppNumArgs == 3 then return ← normHead e.getAppArgs[2]! (fuel - 1)
  if e.isAppOf ``Fin.mk && e.getAppNumArgs == 3 then return ← normHead e.getAppArgs[1]! (fuel - 1)
  if e.isAppOf ``Fin.val && e.getAppNumArgs == 2 then return ← normHead e.getAppArgs[1]! (fuel - 1)
  if e.isAppOf ``Array.mk && e.getAppNumArgs == 2 then return ← normHead e.getAppArgs[1]! (fuel - 1)
  if e.isAppOf ``Array.toList && e.getAppNumArgs == 2 then return ← normHead e.getAppArgs[1]! (fuel - 1)
  let e' ← reduceClassApp e
  if e' != e then return ← normHead e' (fuel - 1)
  return e

partial def lowerVal (e : Expr) : FnM (List Stmt × Leanto.IR.Expr) := do
  let e ← normHead e
  match e with
  | .fvar id =>
    match (← get).names[id]? with
    | some nm => return ([], .var nm)
    | none => throwError "unbound fvar `{← ppExpr e}`"
  | .lit (.natVal n) => return ([], .lit (.nat n))
  | .lit (.strVal s) => return ([], .lit (.str s))
  | .proj s idx st =>
    let (pre, stE) ← lowerVal st
    if s == ``Prod || s == ``MProd then
      return (pre, .prim (if idx == 0 then "prod_fst" else "prod_snd") [stE])
    if s == ``Subtype || s == ``Fin || s == ``Array || s == ``Vector then
      return (pre, stE)
    let info ← ensureType s
    let some (_, flds) := info.ctors.head? | throwError "bad proj on `{s}`"
    let some (some fn) := flds[idx]? | throwError "erased proj {idx} on `{s}`"
    return (pre, .field stE fn)
  | .lam .. =>
    lambdaTelescope e fun xs body => do
      let mut ps : List (String × Ty) := []
      for x in xs do
        let ld ← x.fvarId!.getDecl
        if (← isProp ld.type) || (← whnfR ld.type).isSort then continue
        let t ← ty ld.type
        let nm ← bindVar x.fvarId! ld.userName t
        ps := ps ++ [(nm, t)]
      let rt ← tyOfExpr body
      let b ← withReader (fun c => { c with inLambda := true }) (lowerTo body .ret)
      return ([], .lambda ps rt b)
  | _ =>
    if let some res ← tryLowerPureApp e then return res
    let t ← tyOfExpr e
    let tmp ← fresh `_t (isTemp := true)
    let stmts ← lowerTo e (.assign tmp [])
    return (.declare tmp t :: stmts, .var tmp)

partial def tryLowerPureApp (e : Expr) : FnM (Option (List Stmt × Leanto.IR.Expr)) := do
  if e.isAppOf ``OfNat.ofNat && e.getAppNumArgs >= 2 then
    let as := e.getAppArgs
    let t ← ty as[0]!
    let some n := as[1]!.rawNatLit? | return none
    match t with
    | .nat => return some ([], .lit (.nat n))
    | .int => return some ([], .prim "int_of_nat" [.lit (.nat n)])
    | .uint b => return some ([], .prim s!"uint{b}_of_nat" [.lit (.nat n)])
    | _ => return none
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isFVar then
    let (preF, fv) ← lowerVal fn
    let (preA, vs) ← lowerValueArgs args
    if vs.isEmpty then return some (preF ++ preA, fv)
    return some (preF ++ preA, .apply fv vs)
  let some c := fn.constName? | return none
  if c == ``ite || c == ``dite || c == ``cond || c == ``Bind.bind || c == ``ForIn.forIn ||
     c == ``ForIn'.forIn' || c == ``False.elim || c == ``False.rec || c == ``absurd ||
     c.getString!.endsWith "noConfusion" then
    return none
  if (← matchMatcherApp? e).isSome then return none
  if c.getString!.startsWith "_sparseCasesOn" || c.getString!.startsWith "match_" then return none
  let env ← getEnv
  if Lean.isCasesOnRecursor env c || isRecursor env c then return none
  if c == ``Pure.pure && args.size == 4 then
    match ← detectMonad args[0]! with
    | some .id => return some (← lowerVal args[3]!)
    | some (.except _) =>
      let (pre, v) ← lowerVal args[3]!
      return some (pre, .prim "except_ok" [v])
    | none => return none
  if c == ``GetElem?.getElem? && args.size == 7 then
    let collTy ← whnfR args[0]!
    if collTy.isAppOf ``Array || collTy.isAppOf ``List then
      let (p1, xs) ← lowerVal args[5]!
      let (p2, idx) ← lowerVal args[6]!
      return some (p1 ++ p2, .prim "array_get" [xs, idx])
  if (c == ``MonadExcept.throw || c == ``MonadExceptOf.throw) && args.size >= 5 then
    let (pre, v) ← lowerVal args.back!
    return some (pre, .prim "except_error" [v])
  match c with
  | ``Bool.true => return some ([], .lit (.bool true))
  | ``Bool.false => return some ([], .lit (.bool false))
  | ``Unit.unit | ``PUnit.unit => return some ([], .lit .unit)
  | ``List.nil => return some ([], .prim "list_nil" [])
  | ``List.cons =>
    let (pre, vs) ← lowerValueArgs args
    return some (pre, .prim "list_cons" vs)
  | ``Option.none => return some ([], .prim "option_none" [])
  | ``Option.some =>
    let (pre, vs) ← lowerValueArgs args
    let boxed ← match args[0]? with | some a => pure (← ty a).nullable | none => pure false
    return some (pre, .prim (if boxed then "option_some_boxed" else "option_some") vs)
  | ``Except.ok =>
    let (pre, vs) ← lowerValueArgs args
    return some (pre, .prim "except_ok" vs)
  | ``Except.error =>
    let (pre, vs) ← lowerValueArgs args
    return some (pre, .prim "except_error" vs)
  | ``Prod.mk | ``MProd.mk =>
    let (pre, vs) ← lowerValueArgs args
    return some (pre, .prim "prod_mk" vs)
  | ``Prod.fst | ``MProd.fst =>
    let (pre, vs) ← lowerValueArgs args
    return some (pre, .prim "prod_fst" vs)
  | ``Prod.snd | ``MProd.snd =>
    let (pre, vs) ← lowerValueArgs args
    return some (pre, .prim "prod_snd" vs)
  | ``Nat.zero => return some ([], .lit (.nat 0))
  | ``Nat.succ =>
    let (pre, vs) ← lowerValueArgs args
    return some (pre, .prim "nat_add" (vs ++ [.lit (.nat 1)]))
  | ``Decidable.isTrue => return some ([], .lit (.bool true))
  | ``Decidable.isFalse => return some ([], .lit (.bool false))
  | ``decide =>
    let (pre, vs) ← lowerValueArgs args
    match vs with | [v] => return some (pre, v) | _ => return none
  | ``id =>
    let (pre, vs) ← lowerValueArgs args
    if vs.length == 1 then return some (pre, vs.head!)
    let t ← match args[0]? with | some a => ty a | none => pure .unit
    return some (pre, .lambda [("a", t)] t [.return_ (.var "a")])
  | ``Array.empty | ``Array.mkEmpty | ``Array.emptyWithCapacity =>
    return some ([], .prim "array_empty" [])
  | ``List.contains | ``List.elem =>
    let (pre, vs) ← lowerValueArgs (args.extract (args.size - 2) args.size)
    return some (pre, .prim (if c == ``List.contains then "list_contains" else "list_elem") vs)
  | _ => pure ()
  if let some op := lookupPrim? c then
    let (pre, vs) ← lowerValueArgs args
    return some (pre, .prim op vs)
  match env.find? c with
  | some (.ctorInfo cv) =>
    let info ← ensureType cv.induct
    let some (_, flds) := info.ctors.find? (·.1 == c) | throwError "missing ctor info `{c}`"
    let rawCtor := sanitizeField c
    let mut pre : List Stmt := []
    let mut fieldExprs : List (String × Leanto.IR.Expr) := []
    for (mf, i) in flds.zipIdx do
      if let some fname := mf then
        if let some a := args[cv.numParams + i]? then
          let (p, v) ← lowerVal a
          pre := pre ++ p
          fieldExprs := fieldExprs ++ [(fname, v)]
    return some (pre, .construct cv.induct rawCtor fieldExprs)
  | some (.defnInfo _) =>
    if let some pinfo := env.getProjectionFnInfo? c then
      if !pinfo.fromClass && args.size == pinfo.numParams + 1 then
        let (pre, stE) ← lowerVal args[pinfo.numParams]!
        let sName := pinfo.ctorName.getPrefix
        if sName == ``Prod || sName == ``MProd then
          return some (pre, .prim (if pinfo.i == 0 then "prod_fst" else "prod_snd") [stE])
        if sName == ``Subtype || sName == ``Fin || sName == ``Array || sName == ``Vector then
          return some (pre, stE)
        let info ← ensureType sName
        let some (_, flds) := info.ctors.head? | throwError "bad struct proj `{c}`"
        let some (some fn) := flds[pinfo.i]? | throwError "erased field `{c}`"
        return some (pre, .field stE fn)
    queueFn c (some (← read).self)
    let (pre, vs) ← lowerValueArgs args
    return some (pre, .call c vs)
  | _ => return none

partial def lowerValueArgs (args : Array Expr) : FnM (List Stmt × List Leanto.IR.Expr) := do
  let mut pre : List Stmt := []
  let mut vs : List Leanto.IR.Expr := []
  for a in args do
    if ← isErasedArg a then continue
    let (p, v) ← lowerVal a
    pre := pre ++ p
    vs := vs ++ [v]
  return (pre, vs)

partial def lowerTo (e : Expr) (dest : Dest) : FnM (List Stmt) := do
  let e ← normHead e
  if dest matches .ret then
    let ctx ← read
    if !ctx.inLambda && !ctx.noLoop && e.getAppFn.isConstOf ctx.self then
      let (pre, vs) ← lowerValueArgs e.getAppArgs
      if vs.length == ctx.selfParams.length then
        modify fun s => { s with loops := true }
        let targets := (ctx.selfParams.zip vs).filter fun (p, v) =>
          match v with | .var x => x != p | _ => true
        return pre ++ [.assign targets, .continue_]
  if let .letE nm t v body _ := e then
    if (← isProp t) || (← whnfR t).isSort then
      return ← lowerTo (body.instantiate1 v) dest
    let irT ← ty t
    let (pre, vE) ← lowerVal v
    return ← withLocalDeclD nm t fun x => do
      let vnm ← bindVar x.fvarId! nm irT (isTemp := isTempBinder nm)
      let kStmts ← lowerTo (body.instantiate1 x) dest
      return pre ++ (.let_ vnm irT vE :: kStmts)
  if let .app (.lam nm t body _) v := e then
    if (← isProp t) || (← whnfR t).isSort then
      return ← lowerTo (body.instantiate1 v) dest
    let irT ← ty t
    let (pre, vE) ← lowerVal v
    return ← withLocalDeclD nm t fun x => do
      let vnm ← bindVar x.fvarId! nm irT (isTemp := isTempBinder nm)
      let kStmts ← lowerTo (body.instantiate1 x) dest
      return pre ++ (.let_ vnm irT vE :: kStmts)
  if e.getAppFn.isLambda && e.getAppNumArgs > 0 then
    return ← lowerTo e.headBeta dest
  if let some unfolded ← unfoldMatcher? e then
    return ← lowerTo unfolded dest
  let fn := e.getAppFn
  let args := e.getAppArgs
  if let some c := fn.constName? then
    if c == ``False.elim || c == ``False.rec || c == ``Empty.elim || c == ``absurd ||
       c.getString!.endsWith "noConfusion" then
      return [.unreachable_]
    if c == ``ite && args.size == 5 then
      let (pre, cond) ← lowerVal args[2]!
      let tS ← lowerTo args[3]! dest
      let fS ← lowerTo args[4]! dest
      return pre ++ [.if_ cond tS fS]
    if c == ``dite && args.size == 5 then
      let (pre, cond) ← lowerVal args[2]!
      let tBody ← lambdaTelescope args[3]! fun _ b => lowerTo b dest
      let fBody ← lambdaTelescope args[4]! fun _ b => lowerTo b dest
      return pre ++ [.if_ cond tBody fBody]
    if c == ``cond && args.size == 4 then
      let (pre, cond) ← lowerVal args[1]!
      let tS ← lowerTo args[2]! dest
      let fS ← lowerTo args[3]! dest
      return pre ++ [.if_ cond tS fS]
    let hooks : DoHooks := { normHead := normHead, unfoldMatcher? := unfoldMatcher?, lowerVal := lowerVal, lowerTo := lowerTo }
    if c == ``Bind.bind && args.size == 6 then
      if let some dm ← detectMonad args[0]! then
        return ← lowerBind hooks dm args[2]! args[4]! args[5]! dest
    if c == ``ForIn.forIn && args.size == 8 then
      if let some dm ← detectMonad args[0]! then
        return ← lowerForIn hooks dm args[2]! args[4]! args[5]! args[6]! args[7]! dest
    let env ← getEnv
    if Lean.isCasesOnRecursor env c || isRecursor env c then
      return ← lowerCasesOn c args dest
  match e with
  | .fvar _ | .lit _ | .proj .. | .lam .. =>
    let (pre, v) ← lowerVal e
    return pre ++ deliver dest v
  | _ =>
    if let some (pre, v) ← tryLowerPureApp e then
      return pre ++ deliver dest v
    throwError "unsupported expression: `{← ppExpr e}`"

partial def lowerCasesOn (c : Name) (args : Array Expr) (dest : Dest) : FnM (List Stmt) := do
  let env ← getEnv
  let isRec := isRecursor env c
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
  let finishArm (arm : Expr) (nIh : Nat) (extra : Array Expr) : FnM Expr := do
    let mut cur := arm.consumeMData
    if isRec then
      for _ in [0:nIh] do
        match cur with
        | .lam _ _ b _ =>
          if b.hasLooseBVar 0 then throwError "recursive hypothesis used in `{c}` (not a case split)"
          cur := b.instantiate1 (.const ``Unit.unit [])
        | _ => break
    return (mkAppN cur extra).headBeta
  match indName with
  | ``Bool | ``Decidable =>
    let numP := if indName == ``Decidable then 1 else 0
    let (scrut, alts, extra) := splitArgs numP 2
    let (pre, cond) ← lowerVal scrut
    let fBody ← lambdaTelescope alts[0]! fun _ b => lowerTo (mkAppN b extra).headBeta dest
    let tBody ← lambdaTelescope alts[1]! fun _ b => lowerTo (mkAppN b extra).headBeta dest
    return pre ++ [.if_ cond tBody fBody]
  | ``Nat =>
    let (scrut, alts, extra) := splitArgs 0 2
    let (pre, scV) ← lowerVal scrut
    let zS ← lowerTo (← finishArm alts[0]! 0 extra) dest
    let sArm := alts[1]!.consumeMData
    let sS ← match sArm with
      | .lam nm t b _ =>
        withLocalDeclD nm t fun x => do
          let vnm ← bindVar x.fvarId! nm .nat
          let body ← finishArm (b.instantiate1 x) 1 extra
          let rest ← lowerTo body dest
          pure (.let_ vnm .nat (.prim "nat_sub" [scV, .lit (.nat 1)]) :: rest)
      | _ => lowerTo (← finishArm (mkApp sArm (.lit (.natVal 0))) 1 extra) dest
    return pre ++ [.if_ (.prim "nat_eq" [scV, .lit (.nat 0)]) zS sS]
  | ``Option =>
    let aTyExpr := args[0]!
    let aTy ← ty aTyExpr
    let (scrut, alts, extra) := splitArgs 1 2
    let (pre, scV) ← lowerVal scrut
    let nS ← lowerTo (← finishArm alts[0]! 0 extra) dest
    let (xnm, sS) ← peelOneBinder alts[1]! aTyExpr aTy 0 extra dest
    return pre ++ [.match_ scV (.option aTy) [.mk "none" [] nS, .mk "some" [("val", xnm)] sS] none]
  | ``List =>
    let aTyExpr := args[0]!
    let aTy ← ty aTyExpr
    let listTyExpr := mkApp (.const ``List [.zero]) aTyExpr
    let (scrut, alts, extra) := splitArgs 1 2
    let (pre, scV) ← lowerVal scrut
    let nS ← lowerTo (← finishArm alts[0]! 0 extra) dest
    let (hnm, tnm, cS) ← peelTwoBinders alts[1]! aTyExpr aTy listTyExpr (.list aTy) (if isRec then 1 else 0) extra dest
    return pre ++ [.match_ scV (.list aTy) [.mk "nil" [] nS, .mk "cons" [("head", hnm), ("tail", tnm)] cS] none]
  | ``Except =>
    let eTyExpr := args[0]!; let aTyExpr := args[1]!
    let eTy ← ty eTyExpr; let aTy ← ty aTyExpr
    let (scrut, alts, extra) := splitArgs 2 2
    let (pre, scV) ← lowerVal scrut
    let (enm, eS) ← peelOneBinder alts[0]! eTyExpr eTy 0 extra dest
    let (anm, oS) ← peelOneBinder alts[1]! aTyExpr aTy 0 extra dest
    return pre ++ [.match_ scV (.except eTy aTy) [.mk "error" [("error", enm)] eS, .mk "ok" [("ok", anm)] oS] none]
  | ``Prod | ``MProd =>
    let aTyExpr := args[0]!; let bTyExpr := args[1]!
    let aTy ← ty aTyExpr; let bTy ← ty bTyExpr
    let (scrut, alts, extra) := splitArgs 2 1
    let (pre, scV) ← lowerVal scrut
    let (anm, bnm, bodyS) ← peelTwoBinders alts[0]! aTyExpr aTy bTyExpr bTy 0 extra dest
    return pre ++ [.let_ anm aTy (.prim "prod_fst" [scV]), .let_ bnm bTy (.prim "prod_snd" [scV])] ++ bodyS
  | ``Subtype | ``Fin | ``Array | ``Vector =>
    let numP := if indName == ``Fin || indName == ``Array then 1 else 2
    let (scrut, alts, extra) := splitArgs numP 1
    let (pre, scV) ← lowerVal scrut
    let scTyExpr ← inferType scrut
    let scTy ← ty scTyExpr
    let (vnm, bodyS) ← peelOneBinder alts[0]! scTyExpr scTy 0 extra dest
    return pre ++ [.let_ vnm scTy scV] ++ bodyS
  | _ =>
    let info ← ensureType indName
    let nCtors := info.ctors.length
    let (scrut, alts, extra) := splitArgs info.numParams nCtors
    let (pre, scV) ← lowerVal scrut
    let scTy ← tyOfExpr scrut
    if info.isStruct then
      let (_, flds) := info.ctors.head!
      let (binds, bodyS) ← peelStructBinders alts[0]! flds scV extra dest
      return pre ++ binds ++ bodyS
    else
      let mut arms : List Arm := []
      for ((cname, flds), i) in info.ctors.zipIdx do
        let rawCtor := sanitizeField cname
        let nIh := if isRec then countRecFields env indName cname else 0
        let (bs, bS) ← peelCtorBinders alts[i]! flds nIh extra dest
        arms := arms ++ [.mk rawCtor bs bS]
      return pre ++ [.match_ scV scTy arms none]
where
  countRecFields (env : Environment) (indName ctorName : Name) : Nat :=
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

partial def peelOneBinder (arm : Expr) (tExpr : Expr) (t : Ty) (nIh : Nat) (extra : Array Expr) (dest : Dest) :
    FnM (String × List Stmt) := do
  let (nm, bFn) : Name × (Expr → Expr) := match arm.consumeMData with
    | .lam nm _ b _ => (nm, fun x => b.instantiate1 x)
    | _ => (`v, fun x => mkApp arm x)
  withLocalDeclD nm tExpr fun x => do
    let vnm ← bindVar x.fvarId! nm t
    let mut cur := (bFn x).consumeMData
    for _ in [0:nIh] do
      match cur with
      | .lam _ _ b _ => cur := b.instantiate1 (.const ``Unit.unit [])
      | _ => break
    let body ← lowerTo (mkAppN cur extra).headBeta dest
    return (vnm, body)

partial def peelTwoBinders (arm : Expr) (t1E : Expr) (t1 : Ty) (t2E : Expr) (t2 : Ty) (nIh : Nat)
    (extra : Array Expr) (dest : Dest) : FnM (String × String × List Stmt) := do
  let (n1, n2, bFn) : Name × Name × (Expr → Expr → Expr) := match arm.consumeMData with
    | .lam n1 _ (.lam n2 _ b _) _ => (n1, n2, fun x y => (b.instantiate1 y).instantiate1 x)
    | _ => (`a, `b, fun x y => mkApp2 arm x y)
  withLocalDeclD n1 t1E fun x1 =>
    withLocalDeclD n2 t2E fun x2 => do
      let v1 ← bindVar x1.fvarId! n1 t1
      let v2 ← bindVar x2.fvarId! n2 t2
      let mut cur := (bFn x1 x2).consumeMData
      for _ in [0:nIh] do
        match cur with
        | .lam _ _ b _ => cur := b.instantiate1 (.const ``Unit.unit [])
        | _ => break
      let body ← lowerTo (mkAppN cur extra).headBeta dest
      return (v1, v2, body)

partial def peelStructBinders (arm : Expr) (flds : List (Option String)) (scV : Leanto.IR.Expr)
    (extra : Array Expr) (dest : Dest) : FnM (List Stmt × List Stmt) := do
  let rec go (cur : Expr) (rest : List (Option String)) (binds : List Stmt) : FnM (List Stmt × List Stmt) := do
    match rest, cur.consumeMData with
    | [], e => return (binds, ← lowerTo (mkAppN e extra).headBeta dest)
    | none :: rs, .lam nm fTy b _ =>
      withLocalDeclD nm fTy fun x => go (b.instantiate1 x) rs binds
    | some fname :: rs, .lam nm fTy b _ =>
      let irT ← ty fTy
      withLocalDeclD nm fTy fun x => do
        let vnm ← bindVar x.fvarId! nm irT
        go (b.instantiate1 x) rs (binds ++ [.let_ vnm irT (.field scV fname)])
    | _, e => return (binds, ← lowerTo (mkAppN e extra).headBeta dest)
  go arm flds []

partial def peelCtorBinders (arm : Expr) (flds : List (Option String)) (nIh : Nat) (extra : Array Expr)
    (dest : Dest) : FnM (List (String × String) × List Stmt) := do
  let rec go (cur : Expr) (rest : List (Option String)) (bs : List (String × String)) :
      FnM (List (String × String) × List Stmt) := do
    match rest, cur.consumeMData with
    | [], e =>
      let mut cur := e.consumeMData
      for _ in [0:nIh] do
        match cur with
        | .lam _ _ b _ => cur := b.instantiate1 (.const ``Unit.unit [])
        | _ => break
      return (bs, ← lowerTo (mkAppN cur extra).headBeta dest)
    | none :: rs, .lam nm fTy b _ =>
      withLocalDeclD nm fTy fun x => go (b.instantiate1 x) rs bs
    | some fname :: rs, .lam nm fTy b _ =>
      let irT ← ty fTy
      withLocalDeclD nm fTy fun x => do
        let vnm ← bindVar x.fvarId! nm irT
        go (b.instantiate1 x) rs (bs ++ [(fname, vnm)])
    | _, e => return (bs, ← lowerTo (mkAppN e extra).headBeta dest)
  go arm flds []

end

/-- Lower one function `n` into a `FnDecl`. -/
def lowerFn (n : Name) (exported : Bool) : M FnDecl := do
  checkTrust n
  let fnExpr ← match ← getUnfoldEqnFor? n with
    | some eqName =>
      let ci ← getConstInfo eqName
      forallTelescope ci.type fun xs eq => do
        match eq.eq? with
        | some (_, _, rhs) => mkLambdaFVars xs rhs
        | none => throwError "unfold equation `{eqName}` is not an equality"
    | none =>
      let ci ← getConstInfo n
      match ci.value? with
      | some v => pure v
      | none => throwError "`{n}` is implemented natively (`@[extern]`); not supported"
  let go (noLoop := false) (plain := false) : FnM (FnDecl × Std.HashMap String Ty) := do
    lambdaTelescope fnExpr fun xs body => do
      let mut tps : List String := []
      let mut vps : List (String × Ty) := []
      for x in xs do
        let ld ← x.fvarId!.getDecl
        if ← isProp ld.type then continue
        if (← whnfR ld.type).isSort then
          let nm ← fresh ld.userName
          modify fun s => { s with tyVars := s.tyVars.insert x.fvarId! nm }
          tps := tps ++ [nm]
        else
          let irT ← ty ld.type
          let nm ← bindVar x.fvarId! ld.userName irT
          vps := vps ++ [(nm, irT)]
      let ret ← tyOfExpr body
      let irBody ← withReader (fun c => { c with selfParams := vps.map (·.1), noLoop }) (lowerTo body .ret)
      let st ← get
      let irBody := Leanto.IR.inlineTemps st.temps (Leanto.IR.simpBool (Leanto.IR.inlineTemps st.temps irBody))
      let irBody := Leanto.IR.dropDead (Leanto.IR.mapExprs Leanto.IR.dropUnitStoresE irBody)
      let irBody := if st.loops then Leanto.IR.cursorize vps st.used [.loop irBody] else irBody
      let doc ← Lean.findDocString? (← getEnv) n
      let f : FnDecl := { name := n, typeParams := tps, params := vps, ret, body := irBody,
                          source := ← sourceLoc? n, exported, doc }
      let tys := st.names.fold (init := ({} : Std.HashMap String Ty)) fun m id v =>
        match st.tys[id]? with | some t => m.insert v t | none => m
      if plain then return (f, tys)
      return ((Leanto.IR.unrecurse f tys).getD f, tys)
  let (f, tys) ← (go (noLoop := false)).run { self := n, selfParams := [] } |>.run' {}
  let captured := Leanto.IR.lambdaRefsBlock false {} f.body
  let (f, tys) ← if f.params.any (captured.contains ·.1) && f.body.any (· matches .loop _ | .var_ ..) then
      (go (noLoop := true)).run { self := n, selfParams := [], noLoop := true } |>.run' {}
    else pure (f, tys)
  let plain ← if Leanto.IR.hasLoop f.body then
      (go (noLoop := true) (plain := true)).run { self := n, selfParams := [], noLoop := true } |>.run' {}
    else pure (f, tys)
  modify fun s => { s with plain := s.plain.insert n (plain.1.body, plain.2) }
  return f

end Leanto.MetaLower
