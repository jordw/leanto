import Leanto.Lower.Basic
import Leanto.Lower.Prims
import Leanto.Lower.Do
import Leanto.IR.Simplify
import Leanto.TailLoop

/-!
# Lowering: expression and function lowering

Lowers Lean functions from public `Meta` equations (`getUnfoldEqnFor?`) and
kernel `Expr` into `Leanto.IR.FnDecl`, unfolding `match_1` / `_sparseCasesOn_*`
into `T.casesOn` / non-recursive `T.rec`.

Uses only public `Lean.Meta` APIs.
-/

namespace Leanto.Lower

open Lean Meta
open Leanto.IR (Ty Lit Stmt Arm Field Ctor TypeDecl FnDecl SourceLoc sintSigned)

/-! ## Erased types and helper predicates -/

/-- Whether a kernel type `t` has no runtime representation (`Prop`, `Sort`,
type- or prop-returning arrows like `α → Prop`, or prop-only typeclasses like
`LT`, `LE`, `Membership`). -/
partial def isErasedType (t : Expr) : MetaM Bool := do
  if ← isProp t then return true
  let t ← whnfR t
  if t.isSort then return true
  if t.isForall then
    return ← forallTelescope t fun _ b => isErasedType b
  match t.getAppFn.constName? with
  | some ``LT | some ``LE | some ``Membership | some ``HasSubset | some ``HasSSubset
  | some ``Dvd | some ``HasEquiv => return true
  | _ => return false

def isErasedArg (e : Expr) : MetaM Bool := do
  if ← isProp e then return true
  let t ← inferType e
  isErasedType t

def isRecursor (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.recInfo _) => true
  | _ => false

/-- An inductive whose constructors take no arguments (and no parameters):
an enum in every backend. `Bool` is the host's own boolean. -/
def isEnumLike (env : Environment) (tn : Name) : Bool :=
  tn != ``Bool && tn != ``Unit && tn != ``PUnit && match env.find? tn with
  | some (.inductInfo iv) =>
    iv.numParams == 0 && iv.numIndices == 0 && iv.ctors.all fun c =>
      match env.find? c with
      | some (.ctorInfo cv) => cv.numFields == 0
      | _ => false
  | _ => false

/-- `T` if `ty` is `DecidableEq T`, or `(a b : T) → Decidable (a = b)`. -/
def decEqOf? (t : Expr) : Option Expr :=
  match t with
  | .app (.const ``DecidableEq _) a => some a
  | .forallE _ a (.forallE _ b (.app (.const ``Decidable _)
      (.app (.app (.app (.const ``Eq _) _) (.bvar 1)) (.bvar 0))) _) _ =>
    if a == b then some a else none
  | _ => none

/-! ## Nested Option Boxing & Shape-Keyed Instantiation -/

def nullableArg (t : Expr) : FnM Bool := do
  try return (← ty t).nullable catch _ => return false

def boxedOp (n : Name) (args : Array Expr) (op : IR.Prim) : FnM IR.Prim := do
  let some ci := (← getEnv).find? n | return op
  let mut boxed := #[]
  for i in (optionBVars ci.type).eraseDups do
    if let some t := args[i]? then
      if ← nullableArg t then boxed := boxed.push (i, t)
  let some (_, t) := boxed[0]? | return op
  if boxAgnosticPrims.contains op then return op
  if op == .option_map then
    return match boxed.any (·.1 == 0), boxed.any (·.1 == 1) with
      | true, true => .option_map_boxed_both | true, false => .option_map_boxed_in
      | _, _ => .option_map_boxed_out
  if boxedPrims.contains op then
    match IR.Prim.ofString? (op.name ++ "_boxed") with
    | some p => return p
    | none => throwError "`{n}`: no boxed variant of `{op.name}`"
  throwError "`{n}` with type argument `{← ppExpr t}` is not supported yet: its result would nest `Option`s"

partial def tyTag : Expr → String
  | .const ``PUnit _ | .const ``Unit _ => "Unit"
  | .const (.str _ s) _ => String.ofList (s.toList.filter Char.isAlphanum)
  | .app f a => tyTag f ++ tyTag a
  | .mdata _ e => tyTag e
  | _ => "T"

partial def optionDepth (t : Expr) : Nat :=
  match t.consumeMData with
  | .app (.const ``Option _) a => optionDepth a + 1
  | _ => 0

def maxShapeDepth : Nat := 8

partial def nullableShape (t : Expr) (holes : Array FVarId) : FnM (Expr × Array FVarId) := do
  let t' ← whnfR t.consumeMData
  match t' with
  | .app (.const ``Option us) a =>
    if ← nullableArg a then
      let (a', holes) ← nullableShape a holes
      return (.app (.const ``Option us) a', holes)
    let id ← mkFreshFVarId
    return (.app (.const ``Option us) (.fvar id), holes.push id)
  | .const ``PUnit _ | .const ``Unit _ => return (.const ``Unit [], holes)
  | _ => return (t', holes)

/-- Shape-keyed generic function instantiation for nullable type arguments (`Option`, `Unit`)
and higher-kinded monad arguments (`Option`, `Except ε`, with their `[Monad m]` instances).
Produces `n._boxed.<shape>` in `State.insts` and `State.instVars`. -/
def instCall? (n : Name) (args : Array Expr) : FnM (Option Name) := do
  let env ← getEnv
  let buildKey (xs : Array Expr) : FnM (Array (Option Expr) × Bool × Array FVarId) := do
    let mut key : Array (Option Expr) := #[]
    let mut any := false
    let mut holes : Array FVarId := #[]
    let mut specFVars : Std.HashSet FVarId := {}
    for a in args, i in [0:args.size] do
      let mut handled := false
      if let some x := xs[i]? then
        let ld ← x.fvarId!.getDecl
        let ptyW ← whnfR ld.type
        -- Higher-kinded monad type constructor (`m : Type u → Type v`) at `Option` or `Except ε`
        if let .forallE _ dom cod _ := ptyW then
          if dom.isSort && cod.isSort then
            let aW ← whnfR a
            let aEta := aW.eta
            if aEta.isConstOf ``Option || aEta.isAppOfArity ``Except 1 then
              any := true
              specFVars := specFVars.insert x.fvarId!
              key := key.push (some aEta)
              handled := true
        -- Typeclass instance parameter depending on a specialized monad (`[Monad m]`, etc.)
        if !handled && ld.binderInfo.isInstImplicit && specFVars.any fun fv => ld.type.containsFVar fv then
          let st ← get
          let okFVars := (fvarsInOrder a #[]).all fun id => st.tyVars.contains id
          if okFVars then
            any := true
            key := key.push (some a)
            handled := true
      if !handled then
        let isTypeArg ← do
          if ← isProp a then pure false
          else
            try
              let aty ← whnfR (← inferType a)
              pure aty.isSort
            catch _ => pure false
        if isTypeArg then
          if ← nullableArg a then
            any := true
            let (sh, hs) ← nullableShape a holes
            holes := hs
            key := key.push (some sh)
          else key := key.push none
        else key := key.push none
    return (key, any, holes)
  let (key, any, holes) ← match env.find? n with
    | some ci => forallBoundedTelescope ci.type (some args.size) fun xs _ => buildKey xs
    | none => buildKey #[]
  let mut key := key
  unless any do return none
  while key.back? == some none do key := key.pop
  if key.any (·.any (optionDepth · > maxShapeDepth)) then
    throwError "calling `{n}` with a type argument nesting more than {maxShapeDepth} `Option`s is not supported: in TypeScript, Ruby and Python each depth of nested `Option` needs its own copy of `{n}`, and a function that calls itself at a deeper `Option` (polymorphic recursion) would need one for every depth"
  let fvs := key.foldl (fun acc t? => match t? with | some t => fvarsInOrder t acc | none => acc) #[]
  let st ← get
  let mut names := #[]
  for id in fvs do
    if holes.contains id then
      names := names.push `t
    else if st.tyVars.contains id then
      let nm ← match (← getLCtx).find? id with
        | some ld => pure ld.userName.eraseMacroScopes
        | none => pure `α
      names := names.push nm
    else
      throwError "calling `{n}` at a type that depends on a local value is not supported"
  let eraseLevels (e : Expr) : Expr := e.replace fun
    | .const ``PUnit _ => some (.const ``Unit [])
    | .const c us => some (.const c (us.map fun _ => Level.zero))
    | .sort .zero => some (.sort Level.zero)
    | .sort _ => some (.sort Level.one)
    | _ => none
  key := key.map (·.map fun t => eraseLevels (t.abstract (fvs.map Expr.fvar)))
  if let some m := (← getThe State).instNames[(n, key)]? then return some m
  let named := names.map fun nm => Expr.const (Name.mkSimple (localBase nm).capitalize) []
  let tag := String.join (key.toList.filterMap (·.map fun t => tyTag (t.instantiateRev named)))
  let mut m := (n.str "_boxed").str tag
  let mut i := 2
  while (← getThe State).insts.contains m do
    m := (n.str "_boxed").str s!"{tag}{i}"
    i := i + 1
  modifyThe State fun s => { s with
    insts := s.insts.insert m (n, key),
    instNames := s.instNames.insert (n, key) m,
    instVars := s.instVars.insert m names }
  return some m

/-! ## `!` accessor panic message extraction -/

/-- Extract the exact panic message Lean prints when `!` accessor `n` panics. -/
def bangMessage (n : Name) : CoreM String := do
  let env ← getEnv
  let some v := (env.find? n).bind (·.value?) | return "Error: index out of bounds"
  let lit? (e : Expr) : Option String := match e with | .lit (.strVal s) => some s | _ => none
  let isMsg (e : Expr) := e.isAppOfArity ``panicWithPosWithDecl 7 &&
    (e.getAppArgs.extract 2 7).all fun a => (lit? a).isSome || a.nat?.isSome
  let aux := v.getUsedConstants.filterMap fun c => if n.isPrefixOf c then (env.find? c).bind (·.value?) else none
  let found := (#[v] ++ aux).findSome? (·.find? isMsg)
  match found with
  | some e =>
    let as := e.getAppArgs
    let str (i : Nat) := (lit? as[i]!).getD ""
    let num (i : Nat) := as[i]!.nat?.getD 0
    return s!"PANIC at {str 3} {str 2}:{num 4}:{num 5}: {str 6}"
  | none => return "Error: index out of bounds"

/-! ## Typeclass and matcher reduction -/

/-- Constants that should NOT be unfolded by `reduceClassApp` because `Expr.lean`
handles them directly as primitives, monad combinators, or redirects. -/
def stopClassUnfold (c : Name) : Bool :=
  (lookupPrim? c).isSome ||
  (uintConv? c).isSome ||
  (posFns.lookup c).isSome ||
  (stringPlainFn? c).isSome ||
  (stringPatternFn? c).isSome ||
  (stringSearchFn? c).isSome ||
  (bangOps.find? (·.1 == c)).isSome ||
  (mapPrims.lookup c).isSome ||
  (setPrims.find? (·.1 == c)).isSome ||
  (typedPrims.find? (·.1 == c)).isSome ||
  c == ``Bind.bind || c == ``Pure.pure || c == ``ForIn.forIn || c == ``ForIn'.forIn' ||
  c == ``MonadExcept.throw || c == ``MonadExceptOf.throw || c == ``SeqRight.seqRight ||
  c == ``Std.HashMap.emptyWithCapacity || c == ``Std.HashSet.emptyWithCapacity ||
  c == ``Std.HashMap.mk || c == ``Std.HashSet.mk ||
  c == ``panic || c == ``panicCore || c == ``panicWithPosWithDecl ||
  c == ``Decidable.decide || c == ``decide ||
  c == ``Decidable.isTrue || c == ``Decidable.isFalse || c == ``Decidable.intro ||
  c == ``instDecidableTrue || c == ``instDecidableFalse

/-- Count runtime occurrences of loose `bvar idx` in `e`, skipping erased `Prop`
arguments (`decide`/`Decidable.decide` proposition arg, `Eq`, `LT.lt`, `LE.le`, …). -/
partial def countRuntimeBVar (idx : Nat) (e : Expr) : Nat :=
  let e := e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  if let some c := fn.constName? then
    if (c == ``Decidable.decide || c == ``decide) && args.size >= 2 then
      (args.extract 1 args.size).foldl (fun acc a => acc + countRuntimeBVar idx a) 0
    else if c == ``Eq || c == ``Ne || c == ``HEq || c == ``And || c == ``Or || c == ``Not || c == ``Iff ||
            c == ``LT.lt || c == ``LE.le || c == ``GT.gt || c == ``GE.ge then
      0
    else match e with
      | .app f a => countRuntimeBVar idx f + countRuntimeBVar idx a
      | _ => 0
  else match e with
    | .bvar i => if i == idx then 1 else 0
    | .app f a => countRuntimeBVar idx f + countRuntimeBVar idx a
    | .lam _ d b _ | .forallE _ d b _ => countRuntimeBVar idx d + countRuntimeBVar (idx + 1) b
    | .letE _ t v b _ => countRuntimeBVar idx t + countRuntimeBVar idx v + countRuntimeBVar (idx + 1) b
    | .proj _ _ e => countRuntimeBVar idx e
    | _ => 0

/-- Approximate AST size of `e`, capped at `limit`. -/
partial def exprSize (e : Expr) (limit : Nat := 32) : Nat :=
  go e 0
where
  go (e : Expr) (acc : Nat) : Nat :=
    if acc >= limit then acc
    else match e with
      | .app f a => go a (go f (acc + 1))
      | .lam _ _ b _ => go b (acc + 1)
      | .letE _ _ v b _ => go b (go v (acc + 1))
      | .mdata _ e | .proj _ _ e => go e acc
      | _ => acc + 1

/-- Beta-reduce `mkAppN f args`, binding non-trivial value arguments used more than
once at runtime in a `letE` instead of duplicating them (prevents exponential blowup
in e.g. `max (f l) (f r)` or `compare (f x) (g y)`). When `isMatcher` is true, only
`let`-binds large shared join points (`exprSize > 24`) that take ≥1 value arg. -/
partial def safeBetaN (f : Expr) (args : Array Expr) (isMatcher := false) : MetaM Expr := do
  let rec go (cur : Expr) (i : Nat) : MetaM Expr := do
    if h : i < args.size then
      let a := args[i]
      match cur.consumeMData with
      | .lam nm t b _ =>
        let isOfNatLit := a.isAppOf ``OfNat.ofNat && a.getAppNumArgs >= 2 && a.getAppArgs[1]!.consumeMData.isLit
        let isTrivial := a.isFVar || a.isLit || a.isConst || isOfNatLit || (← isErasedType t)
        let shouldBind ← do
          if isTrivial || countRuntimeBVar 0 b ≤ 1 then pure false
          else if isMatcher then
            if exprSize a 32 ≤ 24 then pure false
            else
              -- Only let-bind non-arrow values or arrows with ≥1 runtime parameter
              let tW ← whnfR t
              if tW.isForall then
                let mut n := 0
                let mut curT := tW
                while curT.isForall do
                  match curT with
                  | .forallE _ d body _ =>
                    if !(← isErasedType d) then n := n + 1
                    curT := body
                  | _ => break
                pure (n > 0)
              else pure true
          else pure true
        if !shouldBind then
          go (b.instantiate1 a) (i + 1)
        else
          let bindNm := if isMatcher then nm else Name.mkSimple s!"_{localBase nm}"
          let rest ← withLocalDeclD bindNm t fun x => do
            let inner ← go (b.instantiate1 x) (i + 1)
            return inner.abstract #[x]
          return .letE bindNm t a rest false
      | _ => return mkAppN cur (args.extract i args.size)
    else
      return cur
  go f 0

/-- Builtin `Max.max` / `Min.min` primitive when applied to `Nat`, `Nat53`, or `Int53`
with the default instance (`isDefaultInst?`): any other, hand-written or
assembled from library pieces (`maxOfLe` over a reversed `≤`), is lowered
through the dictionary instead. -/
def builtinMinMax? (_env : Environment) (c : Name) (args : Array Expr) : MetaM (Option IR.Prim) := do
  if c != ``Max.max && c != ``Min.min then return none
  let some tArg := args[0]? | return none
  let some instArg := args[1]? | return none
  unless ← isDefaultInst? instArg do return none
  let t ← whnfR tArg
  let isMax := c == ``Max.max
  match t.getAppFn.constName? with
  | some ``Nat => return some (if isMax then .nat_max else .nat_min)
  | some ``Leanto.Nat53 => return some (if isMax then .n53_max else .n53_min)
  | some ``Leanto.Int53 => return some (if isMax then .i53_max else .i53_min)
  | _ => return none

/-- Whether the typed primitive `op` may ignore its instance arguments
(`List.contains`/`List.elem`/`Array.contains` compare with the `BEq` at
`args[1]`, `List.sum` adds with the `Add`/`Zero` at `args[1]`/`args[2]`):
only when those are the default instances (`isDefaultInst?`). Otherwise the
generic definition is lowered, and it calls the given dictionary. -/
def primInstOk? (op : IR.Prim) (args : Array Expr) : MetaM Bool := do
  match op with
  | .list_contains | .list_elem =>
    match args[1]? with
    | some inst => isDefaultInst? inst
    | none => pure false
  | .list_sum =>
    match args[1]?, args[2]? with
    | some addInst, some zeroInst =>
      return (← isDefaultInst? addInst) && (← isDefaultInst? zeroInst)
    | _, _ => pure false
  | _ => pure true

/-- Unfold concrete typeclass projections (`HAdd.hAdd`, `BEq.beq`, `Ord.compare`,
`Max.max`, `GetElem.getElem`, `GetElem?.getElem?`, `Decidable` instances, …)
until the head is a concrete implementation (`Nat.add`, `instBEqBallot.beq`, …)
or a polymorphic dictionary projection on a free variable. -/
partial def reduceClassApp (e : Expr) (fuel : Nat := 32) : MetaM Expr := do
  if fuel == 0 then return e
  let e := e.consumeMData
  if e.isAppOf ``OfNat.ofNat then return e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if let .proj s idx st := fn then
    if s == ``Std.HashMap || s == ``Std.HashSet || s == ``String.Slice ||
       s == ``Prod || s == ``MProd || s == ``Subtype || s == ``Fin || s == ``Array || s == ``Vector then
      return e
    -- Don't reduce projections on a bare fvar (polymorphic dictionary parameter)
    if st.consumeMData.isFVar then return e
    let st' ← reduceClassApp st (fuel - 1)
    let stW ← whnfR st'
    if let some v ← reduceProj? (.proj s idx stW) then
      let reduced ← safeBetaN v args
      return ← reduceClassApp reduced (fuel - 1)
    return e
  let some c := fn.constName? | return e
  if stopClassUnfold c then return e
  let env ← getEnv
  if (← builtinMinMax? env c args).isSome then return e
  if isEnumLike env c then return e
  -- Don't unfold a DecidableEq instance on an enum-like inductive
  if let some (.const tn _) := (env.find? c).bind (decEqOf? ·.type) then
    if isEnumLike env tn then return e
  let isClassProj := env.isProjectionFn c && match env.getProjectionFnInfo? c with
    | some info => isClass env info.ctorName.getPrefix
    | none => false
  let shouldUnfold := isClassProj ||
    c == ``bne || c == ``GT.gt || c == ``GE.ge || c == ``LT.lt || c == ``LE.le ||
    c == ``Max.max || c == ``Min.min || c == ``maxOfLe || c == ``minOfLe ||
    c == ``Ord.compare || c == ``compare || c == ``compareOfLessAndEq || c == ``compareOfLessAndBEq ||
    c == ``ToString.toString || c == ``EmptyCollection.emptyCollection ||
    c == ``GetElem.getElem || c == ``GetElem?.getElem? || c == ``GetElem?.getElem! ||
    c == ``HAdd.hAdd || c == ``Add.add || c == ``HSub.hSub || c == ``Sub.sub ||
    c == ``HMul.hMul || c == ``Mul.mul || c == ``HDiv.hDiv || c == ``Div.div ||
    c == ``HMod.hMod || c == ``Mod.mod || c == ``HPow.hPow || c == ``Pow.pow ||
    c == ``HAnd.hAnd || c == ``AndOp.and || c == ``HOr.hOr || c == ``OrOp.or ||
    c == ``HXor.hXor || c == ``XorOp.xor ||
    c == ``HShiftLeft.hShiftLeft || c == ``ShiftLeft.shiftLeft ||
    c == ``HShiftRight.hShiftRight || c == ``ShiftRight.shiftRight ||
    c == ``Neg.neg || c == ``Complement.complement ||
    c == ``Append.append || c == ``HAppend.hAppend ||
    c == ``Inhabited.default || c == ``Zero.zero || c == ``One.one ||
    c == ``Union.union || c == ``Inter.inter || c == ``SDiff.sdiff ||
    c == ``Coe.coe || c == ``CoeT.coe || c == ``CoeHTCT.coe ||
    c == ``CoeHead.coe || c == ``CoeTail.coe || c == ``CoeOut.coe ||
    c == ``NatCast.natCast || c == ``IntCast.intCast ||
    c == `Array.getElem? || c == `Array.getElem! ||
    c == ``decidableGetElem? || c == `decidableGetElem! ||
    (c == ``Except.map && args.size == 5) ||
    (c.getString!.startsWith "inst" && !c.getString!.startsWith "instInhabited")
  if !shouldUnfold then return e
  if isClassProj then
    if let some info := env.getProjectionFnInfo? c then
      let some instArg := args[info.numParams]? | return e
      let instHead := instArg.consumeMData.getAppFn
      if instArg.consumeMData.isFVar then return e
      if let .proj _ _ st := instHead then
        if st.consumeMData.isFVar then return e
      if let some v ← unfoldDefinition? (mkAppN fn (args.take (info.numParams + 1))) then
        let reduced ← safeBetaN v (args.drop (info.numParams + 1))
        if reduced != e then
          return ← reduceClassApp reduced (fuel - 1)
      return e
  if c.getString!.startsWith "inst" && isUserModule env c && args.isEmpty then
    return e
  -- Keep bare `Inhabited` dictionary values as function calls rather than unfolding
  -- to untyped `Inhabited.mk ...` (which breaks Go's `list_get_bang` type inference);
  -- `Inhabited.default inst` still reduces via the `.proj` branch above.
  if c.getString!.startsWith "instInhabited" || c.getString!.endsWith "instInhabited" then
    return e
  if let some ci := env.find? c then
    if let some val := ci.value? then
      let val := val.instantiateLevelParams ci.levelParams fn.constLevels!
      let v' ← safeBetaN val args
      if v' != e then return ← reduceClassApp v' (fuel - 1)
  return e

/-- Unfold a `match_1` or `_sparseCasesOn_*` one step cleanly without duplicating large fallback arms. -/
def unfoldMatcher? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if let some mapp ← matchMatcherApp? e then
    let mci ← getConstInfo mapp.matcherName
    if let some v := mci.value? then
      let val := v.instantiateLevelParams mci.levelParams e.getAppFn.constLevels!
      return some (← safeBetaN val e.getAppArgs (isMatcher := true))
  let some c := e.getAppFn.constName? | return none
  if c.getString!.startsWith "_sparseCasesOn" || c.getString!.startsWith "match_" then
    let ci ← getConstInfo c
    if let some v := ci.value? then
      let val := v.instantiateLevelParams ci.levelParams e.getAppFn.constLevels!
      return some (← safeBetaN val e.getAppArgs (isMatcher := true))
  return none

/-- Count non-erased value arrows in `t` (uninstantiated parameter type). -/
def countValueArrows (t : Expr) : MetaM Nat := do
  if ← isErasedType t then return 0
  forallTelescopeReducing t fun xs _ => do
    let mut n := 0
    for x in xs do
      let ld ← x.fvarId!.getDecl
      if !(← isErasedType ld.type) then n := n + 1
    return n

/-- Apply an IR function value `fv` of IR type `fnTy` to `vs`, eta-expanding
for partial application and chaining `.apply` for over-application. -/
partial def applyIrFn (fv : Leanto.IR.Expr) (fnTy : Ty) (vs : List Leanto.IR.Expr) : FnM Leanto.IR.Expr := do
  if vs.isEmpty then return fv
  match fnTy with
  | .fn ps r =>
    if vs.length == ps.length then
      return .apply fv vs
    else if vs.length > ps.length then
      applyIrFn (.apply fv (vs.take ps.length)) r (vs.drop ps.length)
    else
      let mut xs := #[]
      for t in ps.drop vs.length do
        xs := xs.push (← fresh `a, t)
      return .lambda xs.toList r [.return_ (.apply fv (vs ++ xs.toList.map (.var ·.1)))]
  | _ => return .apply fv vs

/-- Curry a lowered argument `e` if the callee's declared parameter expects `applied`
arguments (`α → β` at `β := Nat → Nat`) while `e` takes more (`Nat → Nat → Nat`). -/
def curryIrArg (applied : Nat) (e : Leanto.IR.Expr) (argTy : Ty) : FnM Leanto.IR.Expr := do
  if applied == 0 then return e
  match argTy with
  | .fn ps r =>
    if ps.length > applied then
      match e with
      | .lambda lps lr lb =>
        if lps.length == ps.length then
          return .lambda (lps.take applied) (.fn (ps.drop applied) lr)
            [.return_ (.lambda (lps.drop applied) lr lb)]
      | _ => pure ()
      let mut first := #[]
      for pt in ps.take applied do first := first.push (← fresh `a, pt)
      let mut rest := #[]
      for pt in ps.drop applied do rest := rest.push (← fresh `b, pt)
      let call := Leanto.IR.Expr.apply e ((first ++ rest).toList.map (.var ·.1))
      return .lambda first.toList (.fn (ps.drop applied) r)
        [.return_ (.lambda rest.toList r [.return_ call])]
    else return e
  | _ => return e

/-- Check whether `e` is `T.ctorIdx a` or `getObjTagNat T a` for an inductive `T`. -/
def ctorIdxExpr? (env : Environment) (e : Expr) : Option (Name × Expr) :=
  let e := e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn.constName?, args with
  | some ``getObjTagNat, #[.const tn _, a] =>
    if (env.find? tn).any (· matches .inductInfo _) then some (tn, a) else none
  | some (.str tn "ctorIdx"), #[a] =>
    if (env.find? tn).any (· matches .inductInfo _) then some (tn, a) else none
  | _, _ => none

/-! ## Main expression lowering -/

/-! ## Trial: a minimal set of primitives (docs/spikes/minimal-core)

With `LEANTO_MINIMAL_CORE` set (`State.minimalCore`), `List.filter`,
`List.find?` and `List.any` are not primitives: they are compiled from Lean's
own definitions (`List.filter` through its `@[csimp]` replacement
`List.filterTR`), like any library function without a primitive. -/

/-- The library functions the trial compiles from Lean (and `List.filterTR`,
`List.filter`'s `@[csimp]` replacement, also a primitive today). -/
def minimalCoreFns : List Name := [``List.filter, `List.filterTR, ``List.find?, ``List.any]

/-- (`minimalCore` 1) For each library function copied per call site: the
positions of its arguments that are fixed in a copy (the type and the
function), and the copy's name stem. -/
def specStatics : List (Name × List Nat × String) := [
  (`List.filterTR, [0, 1], "filter"), (`List.filterTR.loop, [0, 1], "filter_loop"),
  (``List.find?, [0, 1], "find"), (``List.any, [0, 2], "any")
]

/-- `lookupPrim?`, except for `minimalCoreFns` when the trial is on. -/
def primOf? (c : Name) : FnM (Option IR.Prim) := do
  if (← getThe State).minimalCore != 0 && minimalCoreFns.contains c then return none
  return lookupPrim? c

/-- The free variables of `es` and of their types, in the order of the local
context (so a type comes before what has it). -/
def capturedFVars (es : Array Expr) : MetaM (Array Expr) := do
  let lctx ← getLCtx
  let mut seen : Std.HashSet FVarId := {}
  let mut todo : Array FVarId := es.foldl (fun acc e => (collectFVars {} e).fvarIds ++ acc) #[]
  while !todo.isEmpty do
    let id := todo.back!
    todo := todo.pop
    if seen.contains id then continue
    seen := seen.insert id
    if let some ld := lctx.find? id then
      todo := todo ++ (collectFVars {} (← instantiateMVars ld.type)).fvarIds
  let decls := seen.toArray.filterMap lctx.find?
  let decls := decls.qsort (·.index < ·.index)
  return decls.map (·.toExpr)

/-- `fun (x₁ : T₁) … (xₙ : Tₙ) => e` for the free variables `fvs` (a `let`
variable becomes a parameter, its value forgotten). -/
def closeOverFVars (fvs : Array Expr) (e : Expr) : MetaM Expr := do
  let mut r := e.abstract fvs
  for i' in [0:fvs.size] do
    let i := fvs.size - 1 - i'
    let ld ← fvs[i]!.fvarId!.getDecl
    let t := (← instantiateMVars ld.type).abstractRange i fvs
    r := .lam ld.userName t r .default
  return r

/-- (`minimalCore` 1) The definition of a copy of `c` at `args`: `c`'s
unfolding, applied to the fixed arguments (`statics`), as a function of the
others. -/
partial def specBodyOf (c : Name) (lvls : List Level) (args : Array Expr) (statics : List Nat) :
    MetaM Expr := do
  let ci ← getConstInfo c
  let rhs ← match ← getUnfoldEqnFor? c with
    | some eqName =>
      let eqCi ← getConstInfo eqName
      let eqTy := eqCi.type.instantiateLevelParams eqCi.levelParams lvls
      forallTelescope eqTy fun xs eq => do
        match eq.eq? with
        | some (_, _, rhs) => mkLambdaFVars xs rhs
        | none => throwError "unfold equation `{eqName}` is not an equality"
    | none =>
      match ci.value? with
      | some v => pure (v.instantiateLevelParams ci.levelParams lvls)
      | none => throwError "`{c}` is implemented natively (`@[extern]`); not supported"
  let ty := ci.type.instantiateLevelParams ci.levelParams lvls
  let rec go (i : Nat) (appArgs dyns : Array Expr) (cur : Expr) : MetaM Expr := do
    if i == args.size then
      return ← mkLambdaFVars dyns (rhs.beta appArgs)
    match ← whnf cur with
    | .forallE n d b bi =>
      if statics.contains i then
        let a := args[i]!
        if !a.isFVar && (← whnf d).isForall && !(← isProp d) then
          -- a function: a `let` the copy writes in place where applied
          withLetDecl n d a fun x => go (i + 1) (appArgs.push x) (dyns.push x) (b.instantiate1 x)
        else
          go (i + 1) (appArgs.push a) dyns (b.instantiate1 a)
      else
        withLocalDecl n bi d fun x => go (i + 1) (appArgs.push x) (dyns.push x) (b.instantiate1 x)
    | _ => throwError "`{c}`: fewer parameters than arguments"
  go 0 #[] #[] ty

mutual

partial def normHead (e : Expr) (fuel : Nat := 32) : FnM Expr := do
  if fuel == 0 then return e
  let e := e.consumeMData
  -- (minimal-core trial) a copy's fixed function argument, in place
  if let .fvar id := e.getAppFn then
    if let some v := (← get).inlineLams[id]? then
      return ← normHead (mkAppN v e.getAppArgs).headBeta (fuel - 1)
  let fn := e.getAppFn
  let args := e.getAppArgs
  if let some c := fn.constName? then
    let peelAt (arity idx : Nat) : FnM (Option Expr) := do
      if args.size >= arity then
        let inner := mkAppN args[idx]! (args.extract arity args.size)
        return some (← normHead inner.headBeta (fuel - 1))
      else return none
    if c == ``Id.run then if let some r ← peelAt 2 1 then return r
    if c == ``id then if let some r ← peelAt 2 1 then return r
    if c == ``cast then if let some r ← peelAt 4 3 then return r
    if c == ``Eq.mp then if let some r ← peelAt 4 3 then return r
    if c == ``Eq.mpr then if let some r ← peelAt 4 3 then return r
    if c == ``Eq.rec || c == ``Eq.ndrec || c == ``Eq.ndrec_symm then
      if args.size >= 6 then
        let inner := mkAppN args[3]! (args.extract 6 args.size)
        return ← normHead inner.headBeta (fuel - 1)
      else if args.size == 5 then
        return ← normHead args[3]! (fuel - 1)
    if c == ``Eq.recOn then if let some r ← peelAt 6 5 then return r
    if c == ``Eq.casesOn then if let some r ← peelAt 6 5 then return r
    if c == ``Decidable.decide || c == ``decide then if let some r ← peelAt 2 1 then return r
    if c == ``Decidable.intro then if let some r ← peelAt 3 1 then return r
    if c == ``decidable_of_iff || c == ``decidable_of_iff' then if let some r ← peelAt 4 3 then return r
    if c == ``decidable_of_decidable_of_iff || c == ``decidable_of_decidable_of_eq then
      if let some r ← peelAt 4 2 then return r
    if c == ``Subtype.mk then if let some r ← peelAt 4 2 then return r
    if c == ``Subtype.val then if let some r ← peelAt 3 2 then return r
    if c == ``Fin.mk then if let some r ← peelAt 3 1 then return r
    if c == ``Fin.val then if let some r ← peelAt 2 1 then return r
    if c == ``Fin.cast || c == ``Fin.castLE then if let some r ← peelAt 4 3 then return r
    if c == ``Fin.castLT then if let some r ← peelAt 4 2 then return r
    if c == ``Fin.castAdd then if let some r ← peelAt 3 2 then return r
    if c == ``Fin.castSucc then if let some r ← peelAt 2 1 then return r
    if c == ``Vector.mk then if let some r ← peelAt 4 2 then return r
    if c == ``Vector.toArray then if let some r ← peelAt 3 2 then return r
    if c == ``Vector.cast then if let some r ← peelAt 5 4 then return r
    -- `seqKinds` (TypeScript): the conversions stay, as `array_to_list` (Lower/Prims.lean);
    -- `Array.mk l` is `l.toArray`
    let seqKinds := (← getThe State).seqKinds
    if c == ``Array.mk then
      if seqKinds then
        if args.size >= 2 then
          return mkAppN (mkConst ``List.toArray e.getAppFn.constLevels!) args
      else if let some r ← peelAt 2 1 then return r
    if (c == ``Array.toList || c == ``List.toArray) && !seqKinds then
      if let some r ← peelAt 2 1 then return r
    if c == ``List.attach || c == ``Array.attach then if let some r ← peelAt 2 1 then return r
    if c == ``List.attachWith || c == ``Array.attachWith then if let some r ← peelAt 4 1 then return r
    if c == ``List.unattach || c == ``Array.unattach then if let some r ← peelAt 3 2 then return r
    if c == ``Std.HashMap.inner || c == ``Std.DHashMap.inner then if let some r ← peelAt 5 4 then return r
    if c == ``Std.HashSet.inner then if let some r ← peelAt 4 3 then return r
  let e' ← reduceClassApp e
  if e' != e then return ← normHead e' (fuel - 1)
  return e

/-- Apply constant `n` (with levels `lvls`) to `args`, building the full
application with `mk`. Eta-expands partial applications, chains over-applications,
curries higher-order arguments, and skips erased / `skipParam` parameters. -/
partial def applyConst (n : Name) (lvls : List Level) (args : Array Expr)
    (mk : List Leanto.IR.Expr → Leanto.IR.Expr)
    (skipParam : Nat → Expr → BinderInfo → Bool := fun _ _ _ => false)
    (orderFreePos? : Option Nat := none) : FnM (List Stmt × Leanto.IR.Expr) := do
  let ci ← getConstInfo n
  let constTy := ci.type.instantiateLevelParams ci.levelParams lvls
  let paramMeta ← forallTelescopeReducing constTy fun xs _ => do
    let mut out := #[]
    for x in xs, i in [0:xs.size] do
      let ld ← x.fvarId!.getDecl
      let erased ← isErasedType ld.type
      let skipped := erased || skipParam i ld.type ld.binderInfo
      let applied ← if skipped then pure 0 else countValueArrows ld.type
      out := out.push (skipped, applied)
    return out
  let arity := paramMeta.size
  let takeN := min args.size arity
  let mut pre : List Stmt := []
  let mut vs : List Leanto.IR.Expr := []
  for i in [0:takeN] do
    let (skipped, applied) := paramMeta[i]!
    if skipped then continue
    let a := args[i]!
    let (p, v) ←
      if orderFreePos? == some i then lowerOrderFreeVal a
      else lowerVal a
    let v ← if applied > 0 then do
        let aty ← try tyOfExpr a catch _ => pure .unit
        curryIrArg applied v aty
      else pure v
    pre := pre ++ p
    vs := vs ++ [v]
  if args.size == arity then
    return (pre, mk vs)
  if args.size > arity then
    let base := mk vs
    let baseTy ← tyOfExpr (mkAppN (.const n lvls) (args.extract 0 arity))
    let (preExtra, extraVs) ← lowerValueArgs (args.extract arity args.size)
    let res ← applyIrFn base baseTy extraVs
    return (pre ++ preExtra, res)
  -- Partial application: `args.size < arity`
  let remTy ← instantiateForall constTy args
  let remCount := arity - args.size
  forallBoundedTelescope remTy (some remCount) fun remXs retTyExpr => do
    let mut ps : List (String × Ty) := []
    for x in remXs, j in [0:remXs.size] do
      let ld ← x.fvarId!.getDecl
      let i := args.size + j
      let (skipped, _) := paramMeta[i]?.getD (false, 0)
      if skipped || (← isErasedType ld.type) then continue
      let t ← ty ld.type
      let nm ← fresh ld.userName
      ps := ps ++ [(nm, t)]
    let ret ← ty retTyExpr
    if ps.isEmpty then
      return (pre, mk vs)
    return (pre, .lambda ps ret [.return_ (mk (vs ++ ps.map (.var ·.1)))])

/-- If `n` is an order-blind sink (`orderBlindSinks`) whose list argument (at
that table's position `pos`) comes from a `HashMap`/`HashSet` iterator
(`toList`, `keys`, …) or an order-blind `List` operation over one (`map`,
`filter`, `filterMap`), then `some pos`. The sink's result does not observe
the collection's order (`length`, `any`, `all`, `contains`, `elem`, `isEmpty`,
`HashSet.ofList` on an ordered iterator are all order-blind), so the
collection can be lowered as an order-free `iterOps` primitive instead of
being rejected. -/
partial def orderFreeSinkPos? (n : Name) (args : Array Expr) : FnM (Option Nat) := do
  match orderBlindSinks.lookup n with
  | some pos =>
    if let some collArg := args[pos]? then
      let collNorm ← normHead collArg
      if collNorm.getAppFn.constName?.any fun h =>
          (iterOps.lookup h).isSome || (orderBlindMaps.lookup h).isSome then
        return some pos
    return none
  | none => return none

/-- Lower `e` in an order-free position (`HashSet.ofList (s.toList.map f)`,
`m.keys.length`, etc.), allowing `iterOps` through `orderBlindMaps`. -/
partial def lowerOrderFreeVal (e : Expr) : FnM (List Stmt × Leanto.IR.Expr) := do
  let e ← normHead e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if let some c := fn.constName? then
    if let some op := iterOps.lookup c then
      -- Extract the table argument (last value argument)
      let (pre, vs) ← lowerValueArgs (args.extract (args.size - 1) args.size)
      if let [m] := vs then
        return (pre, .prim op [m])
    if let some pos := orderBlindMaps.lookup c then
      if let some op ← primOf? c then
        let op' ← boxedOp c args op
        return ← applyConst c fn.constLevels! args (.prim op') (orderFreePos? := some pos)
      -- trial (docs/spikes/minimal-core): `List.filter` compiled from Lean
      let mc := (← getThe State).minimalCore
      if mc != 0 && minimalCoreFns.contains c then
        let c' := if c == ``List.filter && (← getEnv).contains `List.filterTR then `List.filterTR else c
        if mc == 1 then
          if let some r ← lowerSpecCall c' fn.constLevels! args (some pos) then return r
        else
          queueFn c' (some (← read).self)
          return ← applyConst c' fn.constLevels! args (.call c') (orderFreePos? := some pos)
  lowerVal e

/-- (`minimalCore` 1, docs/spikes/minimal-core) A call of `c` (a
`specStatics` function, fully applied) as a call of a copy of `c` whose fixed
arguments (its type and its function) are those of this call: the locals
they capture become the copy's first parameters. The copy is made once per
module and closed fixed arguments; its own recursive call has the same fixed
arguments, so it is a self call (a loop when in tail position). -/
partial def lowerSpecCall (c : Name) (lvls : List Level) (args : Array Expr)
    (orderFreePos? : Option Nat := none) : FnM (Option (List Stmt × Leanto.IR.Expr)) := do
  let some (_, statics, stem) := specStatics.find? (·.1 == c) | return none
  let env ← getEnv
  let ci ← getConstInfo c
  let arity ← forallTelescopeReducing (ci.type.instantiateLevelParams ci.levelParams lvls) fun xs _ => pure xs.size
  if args.size != arity then return none
  if lvls.any (·.hasParam) || args.any (·.hasMVar) then return none
  -- a local bound to a lambda is that lambda (so the copy's recursive call,
  -- whose function argument a `match` bound to a local, has the same key)
  let lamVars := (← get).lamVars
  let lamVars := (← get).inlineLams.fold (fun m k v => m.insert k v) lamVars
  let through (e : Expr) : Expr := Id.run do
    let mut e := e
    for _ in [0:8] do
      e := e.replace fun
        | .fvar id => lamVars[id]?
        | _ => none
    return e
  let args := args.mapIdx fun i a => if statics.contains i then through a else a
  let staticArgs := (statics.map (args[·]!)).toArray
  let fvs ← capturedFVars staticArgs
  let key ← closeOverFVars fvs (mkAppN (.const c lvls) staticArgs)
  let self := (← read).self
  let st ← getThe State
  let root := (st.specRoot.find? self).getD self
  -- the copy is named in the root function's namespace (generated into its module)
  let b := Id.run do
    let mut n := root
    while !env.contains n && !n.getPrefix.isAnonymous do
      n := n.getPrefix
    return n
  let rootMod := match env.getModuleIdxFor? b with
    | some idx => env.header.moduleNames[idx.toNat]!
    | none => env.mainModule
  let name ← match st.specNames[(rootMod, key)]? with
    | some n => pure n
    | none => do
      let mut nm := b.str s!"{stem}_spec"
      let mut k := 2
      while env.contains nm || (← getThe State).fnSeen.contains nm do
        nm := b.str s!"{stem}_spec{k}"
        k := k + 1
      let body ← closeOverFVars fvs (← specBodyOf c lvls args statics)
      modifyThe State fun s => { s with
        specs := s.specs.insert nm (c, body),
        specNames := s.specNames.insert (rootMod, key) nm,
        specRoot := s.specRoot.insert nm root }
      pure nm
  queueFn name (some self)
  -- the arguments: the captured locals, then the others (as `walkFnParams`
  -- takes the copy's parameters: types and proofs have no value)
  let mut pre : List Stmt := []
  let mut vs : List Leanto.IR.Expr := []
  for fv in fvs do
    let t ← fv.fvarId!.getType
    if (← isProp t) || (← isErasedType t) then continue
    let (p, v) ← lowerVal fv
    pre := pre ++ p
    vs := vs ++ [v]
  for i in [0:args.size] do
    if statics.contains i then continue
    let a := args[i]!
    if ← isErasedArg a then continue
    let (p, v) ← if orderFreePos? == some i then lowerOrderFreeVal a else lowerVal a
    -- a bare `[]` gets a typed `let`, for the hosts that infer type arguments
    let (p, v) ← match v with
      | .prim .list_nil [] | .prim .array_empty [] => do
        let tmp ← fresh `_nil (isTemp := false)
        pure (p ++ [.let_ tmp (← tyOfExpr a) v], Leanto.IR.Expr.var tmp)
      | _ => pure (p, v)
    pre := pre ++ p
    vs := vs ++ [v]
  return some (pre, .call name vs)

/-- Lower a `HashMap`/`HashSet`/typed primitive, dropping `[BEq]`/`[Hashable]`/`[Add]`/`[Zero]`
instance arguments, checking key `BEq` instances, and handling `Array` collection args. -/
partial def lowerTablePrim (n : Name) (lvls : List Level) (args : Array Expr) (op : IR.Prim)
    (withUnit := false) : FnM (List Stmt × Leanto.IR.Expr) := do
  if let some t ← badCollection? n args then
    throwError "`{n}` from a `{← ppExpr t}` is not supported: only a `List` or an `Array` (inserting another table's elements depends on its order)"
  let ci ← getConstInfo n
  -- Check `BEq` instance argument on map/set ops
  if !op.name.startsWith "list_" then
    let mut tyWalk := ci.type.instantiateLevelParams ci.levelParams lvls
    for a in args do
      match tyWalk with
      | .forallE _ d b _ =>
        if d.isAppOf ``BEq then
          if let some k := args[0]? then
            let k ← whnfR k
            if !k.hasFVar && !a.hasFVar then
              if let some m ← keyBEqError? s!"`{n}`" k (some a) then throwError m
        tyWalk := b.instantiate1 a
      | _ => break
  let skipInst (_ : Nat) (d : Expr) (bi : BinderInfo) : Bool :=
    bi.isInstImplicit || d.isAppOf ``BEq || d.isAppOf ``Hashable ||
    d.isAppOf ``Add || d.isAppOf ``Zero || d.isAppOf ``ForIn
  let arrArg := arrayArgOps.contains op
  let (pre, res) ← applyConst n lvls args (fun vs =>
    .prim op (if withUnit then vs ++ [.lit .unit] else vs)) (skipParam := skipInst)
  if arrArg then
    match res with
    | .prim p vs =>
      let vs' ← listOfCollection n args vs
      return (pre, .prim p vs')
    | other => return (pre, other)
  return (pre, res)

/-- Lower an ordered map or set operation (`orderedPrims`). The comparator
argument (a `α → α → Ordering`) is dropped: the map orders its keys by their
type's builtin `compare` (docs/design.md §3.3.1), which `lowerTy` checked. The
constructors carry the key kind (`"nat"`, `"string"`, …) that the map's
comparator is made from. An `Array` argument is a `List` to the primitive. -/
partial def lowerOrderedPrim (n : Name) (lvls : List Level) (args : Array Expr) (op : IR.Prim)
    (withUnit : Bool) : FnM (List Stmt × Leanto.IR.Expr) := do
  -- the comparator: `α → α → Ordering`, or `autoParam (α → α → Ordering) _` for an explicit one
  let skipCmp (_ : Nat) (d : Expr) (_ : BinderInfo) : Bool :=
    let d := if d.isAppOfArity ``autoParam 2 then d.appFn!.appArg! else d
    d.getForallBody.isConstOf ``Ordering
  let ctor := op == (IR.Prim.tmap .empty) || op == (IR.Prim.tmap .of_list) || op == (IR.Prim.tmap .set_of_list)
  let kindLit : List Leanto.IR.Expr ← if !ctor then pure [] else do
    let some a := args[0]? | throwError "partial application of `{n}` is not supported"
    let kt ← ty a
    let some kind := kt.orderedKind? | throwError "`{n}`: the keys of type `{← ppExpr a}` have no ordered-map comparison (docs/design.md §3.3.1)"
    pure [.lit (.str kind)]
  let arrArg := n == ``Std.TreeMap.ofArray || n == ``Std.TreeSet.ofArray
  let (pre, res) ← applyConst n lvls args (fun vs =>
    .prim op (kindLit ++ (if withUnit then vs ++ [.lit .unit] else vs))) (skipParam := skipCmp)
  match res with
  | .prim p vs =>
    if arrArg then
      -- the collection is the last argument of `ofArray`
      match vs.reverse with
      | xs :: rest => return (pre, .prim p (.prim .array_to_list [xs] :: rest).reverse)
      | [] => return (pre, res)
    return (pre, .prim p vs)
  | other => return (pre, other)

/-- Lower string position & search functions (`posFns`, `stringSearchFn?`, `splitIterOp?`). -/
partial def lowerPosConst? (n : Name) (lvls : List Level) (args : Array Expr) :
    FnM (Option (List Stmt × Leanto.IR.Expr)) := do
  if n == ``String.Pos.Raw.mk || n == ``String.Pos.mk || n == ``String.Slice.Pos.mk then
    return some (← applyConst n lvls args fun vs => vs.getLast?.getD (.lit (.nat 0)))
  if let some f := posFns.lookup n then
    let r ← match f with
      | .prim op => applyConst n lvls args (.prim op)
      | .impl g =>
        queueFn g (some (← read).self)
        applyConst n lvls args (.call g)
      | .arg i => applyConst n lvls args fun vs => vs.reverse[i]?.getD (.lit .unit)
      | .atEnd => applyConst n lvls args fun vs => match vs with
        | [s, p] => .prim .nat_eq [p, .prim .string_utf8_size [s]]
        | vs => .prim .nat_eq vs
      | .eq => applyConst n lvls args fun vs => .prim .nat_eq (vs.drop (vs.length - 2))
      | .zero => applyConst n lvls args fun _ => .lit (.nat 0)
      | .next =>
        queueFn ``Char.utf8Size (some (← read).self)
        applyConst n lvls args fun vs => match vs with
          | [s, p] => .prim .nat_add [p, .call ``Char.utf8Size [.prim .string_get [s, p]]]
          | vs => .prim .nat_add vs
      | .atEndRaw => applyConst n lvls args fun vs => match vs with
        | [s, p] => .prim .nat_le [.prim .string_utf8_size [s], p]
        | vs => .prim .nat_le vs
    return some r
  if let some (op, ti, pos) := stringSearchFn? n then
    let some ρRaw := args[ti]? | throwError "partial application of `{n}` is not supported"
    let ρ ← whnfR ρRaw
    let kind ← if ρ.isConstOf ``String || ρ.isConstOf ``String.Slice then pure "S"
      else if ρ.isConstOf ``Char then pure "C"
      else if ρ matches .forallE _ (.const ``Char _) (.const ``Bool _) _ then pure "P"
      else throwError "`{n}` is supported with a `String`, `Char` or `Char → Bool` pattern (not `{← ppExpr ρ}`)"
    unless pos.all (· < args.size) do throwError "partial application of `{n}` is not supported"
    let (pre, vs) ← lowerValueArgs (pos.toArray.map (args[·]!))
    if let (some s, some pat) := (vs.head?, vs.getLast?) then
      let q := if vs.length == 3 then vs[1]! else .lit (.nat 0)
      let pred ← if kind == "C" then do
          let x ← fresh `c
          pure (Leanto.IR.Expr.lambda [(x, .char)] .bool [.return_ (.prim .char_eq [.var x, pat])])
        else pure pat
      let size := Leanto.IR.Expr.prim .string_utf8_size [s]
      let fwd := if kind == "S" then Leanto.IR.Expr.prim .string_find_str [s, pat, q]
        else .prim .string_find [s, pred, q]
      match op with
      | "stringFind?" => return some (pre, fwd)
      | "stringFind" | "posFind" => return some (pre, .prim .option_get_d [fwd, size])
      | "stringRevFind?" | "posRevFind?" =>
        if kind == "S" then throwError "`{n}` with a `{← ppExpr ρ}` pattern is not supported"
        return some (pre, .prim .string_rev_find [s, pred, if vs.length == 3 then q else size])
      | _ => pure ()
    let impl := Name.mkStr `Leanto.Impl s!"{op}{kind}"
    unless (← getEnv).contains impl do
      throwError "`{n}` with a `{← ppExpr ρ}` pattern is not supported"
    queueFn impl (some (← read).self)
    return some (pre, .call impl vs)
  if ← splitIterOp? n args then
    let some it := args[3]? | throwError "partial application of `{n}` is not supported"
    let (pre, x) ← lowerVal it
    return some (pre, if n == ``Std.Iter.toList then x else .prim .array_to_list [x])
  return none

/-- Try to optimize `Nat.beq`/`Nat.decEq`/`instDecidableEqNat` on enum `ctorIdx`s
(including `let`-bound `ctorIdx` variables) into `enum_eq`. -/
partial def tryEnumEq? (args : Array Expr) : FnM (Option (List Stmt × Leanto.IR.Expr)) := do
  if args.size != 2 then return none
  let env ← getEnv
  let a0 ← normHead args[0]!
  let a1 ← normHead args[1]!
  let resolveCtorIdx (e : Expr) : FnM (Option (Name × Expr)) := do
    if let some r := ctorIdxExpr? env e then return some r
    if let .fvar id := e then return (← get).ctorIdxVars[id]?
    return none
  let handle (tn : Name) (xE : Expr) (other : Expr) : FnM (Option (List Stmt × Leanto.IR.Expr)) := do
    unless isEnumLike env tn do return none
    let info ← ensureType tn
    if let some (tn', yE) ← resolveCtorIdx other then
      if tn' != tn then return none
      let (p1, x) ← lowerVal xE
      let (p2, y) ← lowerVal yE
      return some (p1 ++ p2, .prim .enum_eq [x, y])
    if let some k := other.nat? then
      let some (cname, _) := info.ctors[k]? | return none
      let (p1, x) ← lowerVal xE
      return some (p1, .prim .enum_eq [x, .construct tn (sanitizeField cname) []])
    return none
  if let some (tn, xE) ← resolveCtorIdx a0 then
    return ← handle tn xE a1
  if let some (tn, yE) ← resolveCtorIdx a1 then
    return ← handle tn yE a0
  return none

partial def lowerVal (e : Expr) : FnM (List Stmt × Leanto.IR.Expr) := do
  let e ← normHead e
  -- Check if `e` is a builtin `BEq` dictionary coming from a `Std.*Package` order package
  if ofOrderPackage e then
    if let some (elemTyExpr, op) ← nativeBEq? (← inferType e) then
      let _ ← ensureType ``BEq
      let et ← ty elemTyExpr
      let aNm ← fresh `a
      let bNm ← fresh `b
      let lam := Leanto.IR.Expr.lambda [(aNm, et), (bNm, et)] .bool [.return_ (.prim op [.var aNm, .var bNm])]
      return ([], .construct ``BEq "mk" [("beq", lam)])
  match e with
  | .fvar id =>
    match (← get).names[id]? with
    | some nm => return ([], .var nm)
    | none => throwError "unbound fvar `{← ppExpr e}`"
  | .lit (.natVal n) => return ([], .lit (.nat n))
  | .lit (.strVal s) => return ([], .lit (.str s))
  | .proj s idx st =>
    if s == ``String.Slice then throwError slicePositionsError
    let (pre, stE) ← lowerVal st
    if s == ``Prod || s == ``MProd || s == ``PProd then
      return (pre, .prim (if idx == 0 then .prod_fst else .prod_snd) [stE])
    if s == ``Subtype || s == ``Fin || s == ``Array || s == ``Vector ||
       s == ``String.Pos || s == ``String.Slice.Pos || s == ``String.Pos.Raw ||
       s == ``Std.HashMap || s == ``Std.HashSet || s == ``Decidable then
      return (pre, stE)
    if s == ``Char then
      return (pre, .prim .char_val [stE])
    if s == ``Leanto.Nat53 then
      return (pre, .prim .n53_to_nat [stE])
    if s == ``Leanto.Int53 then
      return (pre, .prim .i53_to_int [stE])
    if s == ``Std.DHashMap.Raw && idx == 0 then
      return (pre, .prim .map_size [stE])
    let info ← ensureType s
    let some (_, flds) := info.ctors.head? | throwError "bad proj on `{s}`"
    let some (some fn) := flds[idx]? | throwError "erased proj {idx} on `{s}`"
    return (pre, .field stE fn)
  | .lam .. =>
    lambdaTelescope e fun xs body => do
      let mut ps : List (String × Ty) := []
      for x in xs do
        let ld ← x.fvarId!.getDecl
        if ← isErasedType ld.type then continue
        let t ← ty ld.type
        let nm ← bindVar x.fvarId! ld.userName t
        ps := ps ++ [(nm, t)]
      let rt ← tyOfExpr body
      let b ← withReader (fun c => { c with inLambda := true }) (lowerTo body .ret)
      return ([], .lambda ps rt b)
  | .letE nm t v body _ =>
    if ← isErasedType t then
      return ← lowerVal (body.instantiate1 v)
    let irT ← ty t
    let vN ← normHead v
    let cidx? := ctorIdxExpr? (← getEnv) vN
    let (preV, vE) ← lowerVal vN
    withLocalDeclD nm t fun x => do
      let vnm ← bindVar x.fvarId! nm irT (isTemp := isTempBinder nm)
      if vE matches .prim .map_empty _ || vE matches .prim (IR.Prim.tmap .empty) _ then
        modify fun s => { s with temps := s.temps.erase vnm }
      if let some ci := cidx? then
        modify fun s => { s with ctorIdxVars := s.ctorIdxVars.insert x.fvarId! ci }
      if vN.consumeMData.isLambda then
        modify fun s => { s with lamVars := s.lamVars.insert x.fvarId! vN }
      let (preB, bE) ← lowerVal (body.instantiate1 x)
      return (preV ++ (.let_ vnm irT vE :: preB), bE)
  | .app (.lam nm t body _) v =>
    if ← isErasedType t then
      return ← lowerVal (body.instantiate1 v)
    let irT ← ty t
    let vN ← normHead v
    let cidx? := ctorIdxExpr? (← getEnv) vN
    let (preV, vE) ← lowerVal vN
    withLocalDeclD nm t fun x => do
      let vnm ← bindVar x.fvarId! nm irT (isTemp := isTempBinder nm)
      if vE matches .prim .map_empty _ || vE matches .prim (IR.Prim.tmap .empty) _ then
        modify fun s => { s with temps := s.temps.erase vnm }
      if let some ci := cidx? then
        modify fun s => { s with ctorIdxVars := s.ctorIdxVars.insert x.fvarId! ci }
      if vN.consumeMData.isLambda then
        modify fun s => { s with lamVars := s.lamVars.insert x.fvarId! vN }
      let (preB, bE) ← lowerVal (body.instantiate1 x)
      return (preV ++ (.let_ vnm irT vE :: preB), bE)
  | _ =>
    if e.getAppFn.isLambda && e.getAppNumArgs > 0 then
      return ← lowerVal e.headBeta
    if let some res ← tryLowerPureApp e then return res
    let t ← tyOfExpr e
    let tmp ← fresh `_t (isTemp := true)
    let stmts ← lowerTo e (.assign tmp [])
    return (.declare tmp t :: stmts, .var tmp)

partial def tryLowerPureApp (e : Expr) : FnM (Option (List Stmt × Leanto.IR.Expr)) := do
  -- `OfNat.ofNat` literals for Nat, Int, UInt8/16/32/64, USize, Fin, Nat53, Int53
  if e.isAppOf ``OfNat.ofNat && e.getAppNumArgs >= 2 then
    let as := e.getAppArgs
    let tyArg ← whnfR as[0]!
    let t ← ty tyArg
    if let some n := (← normHead as[1]!).nat? then
      match t with
      | .nat =>
        if tyArg.isAppOfArity ``Fin 1 then
          if let some m := (← normHead tyArg.appArg!).nat? then
            if m > 0 then return some ([], .lit (.nat (n % m)))
        else
          return some ([], .lit (.nat n))
      | .int => return some ([], .prim .int_of_nat [.lit (.nat n)])
      | .uint b => return some ([], .lit (.nat (n % (1 <<< b))))
      | .sint b => return some ([], .lit (.sint b (sintSigned (Int.ofNat n) b)))
      | .bounded false => return some ([], .prim .n53_of_nat [.lit (.nat n)])
      | .bounded true => return some ([], .prim .i53_of_nat [.lit (.nat n)])
      | _ => pure ()
    -- Fallback: unfold `OfNat.ofNat` if concrete (e.g. `Fin m` with dynamic `m`, user `OfNat`)
    if let some instArg := as[2]? then
      if !instArg.consumeMData.isFVar then
        if let some v ← unfoldDefinition? e then
          let v' := v.headBeta
          if v' != e then return some (← lowerVal v')
  -- `Float`'s special values: their bits are public (the model's `pack` of
  -- `.notANumber` / `.infinity`); a `Float.nan`/`Float.inf` constant is the
  -- literal value. Everything else (`2.5`, `1e300`, `(5 : Float)`, variable
  -- `Float.ofNat`/`ofInt`/`ofScientific` calls) lowers through the runtime
  -- primitives `float_of_scientific`, `float_of_nat`, `float_of_int` and
  -- `float_of_bits`, which reproduce Lean's rounding exactly (
  -- docs/design.md §3.3).
  if !e.isApp && e.isConstOf ``Float.nan then
    return some ([], .lit (.float Leanto.IR.nanBits))
  if !e.isApp && e.isConstOf ``Float.inf then
    return some ([], .lit (.float 0x7FF0000000000000))
  let fn := e.getAppFn
  let args := e.getAppArgs
  -- Local function application (fvar or arbitrary non-const head like a dictionary field projection)
  if fn.isFVar then
    let (preF, fv) ← lowerVal fn
    let (preA, vs) ← lowerValueArgs args
    let fnTy ← match (← get).tys[fn.fvarId!]? with
      | some t => pure t
      | none => tyOfExpr fn
    let res ← applyIrFn fv fnTy vs
    return some (preF ++ preA, res)
  if fn.isProj then
    let (preF, fv) ← lowerVal fn
    let (preA, vs) ← lowerValueArgs args
    let fnTy ← tyOfExpr fn
    let res ← applyIrFn fv fnTy vs
    return some (preF ++ preA, res)
  let some c := fn.constName? | return none
  let lvls := fn.constLevels!
  if c == ``sorryAx then
    throwError "`sorry` (`sorryAx`) is not allowed in exported code or its dependencies"
  if c == ``ite || c == ``dite || c == ``cond || c == ``Bind.bind || c == ``ForIn.forIn ||
     c == ``ForIn'.forIn' || c == ``False.elim || c == ``False.rec || c == ``Empty.elim ||
     c == ``absurd || c.getString!.endsWith "noConfusion" then
    return none
  if (← matchMatcherApp? e).isSome then return none
  if c.getString!.startsWith "_sparseCasesOn" || c.getString!.startsWith "match_" then return none
  let env ← getEnv
  if Lean.isCasesOnRecursor env c || isRecursor env c then return none
  -- Monad `pure` / `throw`
  if c == ``Pure.pure && args.size == 4 then
    match ← detectMonad args[0]! with
    | some .id => return some (← lowerVal args[3]!)
    | some (.except _) =>
      let (pre, v) ← lowerVal args[3]!
      return some (pre, .prim .except_ok [v])
    | some .option =>
      let op := if ← nullableArg args[2]! then .option_some_boxed else .option_some
      let (pre, v) ← lowerVal args[3]!
      return some (pre, .prim op [v])
    | none => return none
  if (c == ``MonadExcept.throw || c == ``MonadExceptOf.throw) && args.size >= 5 then
    let (pre, v) ← lowerVal args.back!
    return some (pre, .prim .except_error [v])
  -- Builtin `Max.max` / `Min.min` on `Nat`, `Nat53`, `Int53`
  if let some op ← builtinMinMax? env c args then
    let skipInst (_ : Nat) (_ : Expr) (bi : BinderInfo) : Bool := bi.isInstImplicit
    return some (← applyConst c lvls args (.prim op) (skipParam := skipInst))
  -- Polymorphic or concrete class projection applied to a dictionary (e.g. `BEq.beq inst a b`, `Inhabited.default inst`)
  if let some pinfo := env.getProjectionFnInfo? c then
    if pinfo.fromClass && args.size >= pinfo.numParams + 1 then
      let instArg := args[pinfo.numParams]!
      let (preI, instE) ← lowerVal instArg
      let clsName := pinfo.ctorName.getPrefix
      let info ← ensureType clsName
      let some (_, flds) := info.ctors.head? | throwError "bad class proj `{c}`"
      let some (some fname) := flds[pinfo.i]? | throwError "erased class field `{c}`"
      let fieldExpr := Leanto.IR.Expr.field instE fname
      let extraArgs := args.extract (pinfo.numParams + 1) args.size
      if extraArgs.isEmpty then
        return some (preI, fieldExpr)
      let fieldTy ← tyOfExpr (mkAppN fn (args.take (pinfo.numParams + 1)))
      let (preA, vs) ← lowerValueArgs extraArgs
      let res ← applyIrFn fieldExpr fieldTy vs
      return some (preI ++ preA, res)
  -- Builtin `BEq` instance as a dictionary value (avoids lowering `Std.*Package` or `instBEqOfDecidableEq`):
  -- only the default instance (`isDefaultInst?`), never one assembled from library
  -- pieces (`beqOfOrd (Ord.on inferInstance String.toLower)`), which is lowered as written
  if let some (elemTyExpr, op) ← nativeBEq? (← inferType e) then
    if ← isDefaultInst? e then
      let _ ← ensureType ``BEq
      let et ← ty elemTyExpr
      let aNm ← fresh `a
      let bNm ← fresh `b
      let lam := Leanto.IR.Expr.lambda [(aNm, et), (bNm, et)] .bool [.return_ (.prim op [.var aNm, .var bNm])]
      return some ([], .construct ``BEq "mk" [("beq", lam)])
  -- `panic!`, `panicCore`, `panicWithPosWithDecl`
  if c == ``panicWithPosWithDecl && args.size >= 7 then
    let α := args[0]!
    let inst := args[1]!
    let modStr := match (← normHead args[2]!) with | .lit (.strVal s) => s | _ => ""
    let declStr := match (← normHead args[3]!) with | .lit (.strVal s) => s | _ => ""
    let lineNum := (← normHead args[4]!).nat?.getD 0
    let colNum := (← normHead args[5]!).nat?.getD 0
    let prefix_ := s!"PANIC at {declStr} {modStr}:{lineNum}:{colNum}: "
    let (preM, msgE) ← match ← normHead args[6]! with
      | .lit (.strVal s) => pure ([], Leanto.IR.Expr.lit (.str (prefix_ ++ s)))
      | mExpr => do
        let (pm, mv) ← lowerVal mExpr
        pure (pm, .prim .string_append [.lit (.str prefix_), mv])
    let (preD, defE) ← lowerDefaultVal α inst
    let extraArgs := args.extract 7 args.size
    if extraArgs.isEmpty then
      return some (preM ++ preD, .prim .panic [msgE, defE])
    let baseTy ← ty α
    let (preE, evs) ← lowerValueArgs extraArgs
    let res ← applyIrFn (.prim .panic [msgE, defE]) baseTy evs
    return some (preM ++ preD ++ preE, res)
  if (c == ``panic || c == ``panicCore) && args.size >= 3 then
    let α := args[0]!
    let inst := args[1]!
    let (preM, msgE) ← lowerVal args[2]!
    let (preD, defE) ← lowerDefaultVal α inst
    let extraArgs := args.extract 3 args.size
    if extraArgs.isEmpty then
      return some (preM ++ preD, .prim .panic [msgE, defE])
    let baseTy ← ty α
    let (preE, evs) ← lowerValueArgs extraArgs
    let res ← applyIrFn (.prim .panic [msgE, defE]) baseTy evs
    return some (preM ++ preD ++ preE, res)
  -- String positions, searches, slices, patterns
  if let some r ← lowerPosConst? c lvls args then return some r
  if (`Std.Iter).isPrefixOf c || (`Std.IterM).isPrefixOf c then
    throwError iterError
  if let some impl := stringPlainFn? c then
    match impl with
    | none => return some (← applyConst c lvls args fun | [x] => x | vs => vs.head!)
    | some f =>
      queueFn f (some (← read).self)
      return some (← applyConst c lvls args (.call f))
  if let some (op, si, pi, ri) := stringPatternFn? c then
    let some ρRaw := args[0]? | throwError "partial application of `{c}` is not supported"
    let ρ ← whnfR ρRaw
    let kind ← if ρ.isConstOf ``String || ρ.isConstOf ``String.Slice then pure "S"
      else if ρ.isConstOf ``Char then pure "C"
      else if ρ matches .forallE _ (.const ``Char _) (.const ``Bool _) _ then pure "P"
      else throwError "`{c}` is supported with a `String`, `Char` or `Char → Bool` pattern (not `{← ppExpr ρ}`)"
    if op == "Replace" then
      let some αRaw := args[4]? | throwError "partial application of `{c}` is not supported"
      let α ← whnfR αRaw
      unless α.isConstOf ``String || α.isConstOf ``String.Slice do
        throwError "`{c}` is supported with a `String` replacement (not `{← ppExpr α}`)"
    let impl := match op, kind with
      | "StartsWith", "S" => ``Leanto.Impl.stringStartsWith
      | "StartsWith", "C" => ``Leanto.Impl.stringStartsWithChar
      | "EndsWith", "S" => ``Leanto.Impl.stringEndsWith
      | "EndsWith", "C" => ``Leanto.Impl.stringEndsWithChar
      | _, _ => Name.mkStr `Leanto.Impl s!"string{op}{kind}"
    let pos := [si, pi] ++ ri.toList
    unless pos.all (· < args.size) do throwError "partial application of `{c}` is not supported"
    let (pre, vs) ← lowerValueArgs (pos.toArray.map (args[·]!))
    if kind == "S" && (op == "Contains" || op == "Replace") then
      return some (pre, .prim (if op == "Contains" then .string_contains else .string_replace) vs)
    queueFn impl (some (← read).self)
    return some (pre, .call impl vs)
  -- Short-circuiting `&&` / `||` when the RHS has statements (`pre` non-empty)
  if (c == ``Bool.and || c == ``and || c == ``Bool.or || c == ``or) && args.size == 2 then
    let isAnd := c == ``Bool.and || c == ``and
    let (preA, va) ← lowerVal args[0]!
    let (preB, vb) ← lowerVal args[1]!
    if preB.isEmpty then
      return some (preA, .prim (if isAnd then .bool_and else .bool_or) [va, vb])
    let tmp ← fresh `_b (isTemp := true)
    let br := if isAnd then
        Stmt.if_ va (preB ++ [.assign [(tmp, vb)]]) [.assign [(tmp, .lit (.bool false))]]
      else
        Stmt.if_ va [.assign [(tmp, .lit (.bool true))]] (preB ++ [.assign [(tmp, vb)]])
    return some (preA ++ [.declare tmp .bool, br], .var tmp)
  -- `enum_eq` optimization on enum-like inductives
  if c == ``instDecidableEqNat || c == ``Nat.decEq || c == ``Nat.beq then
    if let some r ← tryEnumEq? args then return some r
  if let some (.const tn _) := (env.find? c).bind (decEqOf? ·.type) then
    if (tn == ``Unit || tn == ``PUnit) && args.size == 2 then
      return some ([], .lit (.bool true))
    if isEnumLike env tn && args.size == 2 then
      let (p1, a) ← lowerVal args[0]!
      let (p2, b) ← lowerVal args[1]!
      return some (p1 ++ p2, .prim .enum_eq [a, b])
  if c == ``getObjTagNat then
    if let some (tn, a) := ctorIdxExpr? env e then
      let f := tn.str "ctorIdx"
      queueFn f (some (← read).self)
      let (pre, v) ← lowerVal a
      return some (pre, .call f [v])
  -- Core builtin constructors & special library redirects
  match c with
  | ``Bool.true => return some ([], .lit (.bool true))
  | ``Bool.false => return some ([], .lit (.bool false))
  | ``Unit.unit | ``PUnit.unit => return some ([], .lit .unit)
  | ``Nat.zero => return some ([], .lit (.nat 0))
  | ``Nat.succ => return some (← applyConst c lvls args fun vs => .prim .nat_add (vs ++ [.lit (.nat 1)]))
  | ``Int.negSucc =>
    return some (← applyConst c lvls args fun vs =>
      .prim .int_neg [.prim .int_of_nat [.prim .nat_add (vs ++ [.lit (.nat 1)])]])
  | ``List.nil => return some (← applyConst c lvls args (.prim .list_nil))
  | ``List.cons =>
    let (pre, res) ← applyConst c lvls args (.prim .list_cons)
    if let .prim .list_cons [.lambda ps r body, tl] := res then
      let fnTy := Ty.fn (ps.map (·.2)) r
      let tmp ← fresh `_f (isTemp := false)
      return some (pre ++ [.let_ tmp fnTy (.lambda ps r body)], .prim .list_cons [.var tmp, tl])
    return some (pre, res)
  | ``Option.none => return some (← applyConst c lvls args (.prim .option_none))
  | ``Option.some =>
    let op ← match args[0]? with
      | some a => pure (if ← nullableArg a then .option_some_boxed else .option_some)
      | none => pure .option_some
    return some (← applyConst c lvls args (.prim op))
  | ``Except.ok => return some (← applyConst c lvls args (.prim .except_ok))
  | ``Except.error => return some (← applyConst c lvls args (.prim .except_error))
  | ``Prod.mk | ``MProd.mk => return some (← applyConst c lvls args (.prim .prod_mk))
  | ``Prod.fst | ``MProd.fst => return some (← applyConst c lvls args (.prim .prod_fst))
  | ``Prod.snd | ``MProd.snd => return some (← applyConst c lvls args (.prim .prod_snd))
  | ``Decidable.isTrue | ``instDecidableTrue => return some ([], .lit (.bool true))
  | ``Decidable.isFalse | ``instDecidableFalse => return some ([], .lit (.bool false))
  | ``id =>
    return some (← applyConst c lvls args fun | [v] => v | vs => vs.headD (.lit .unit))
  | ``Array.empty | ``Array.mkEmpty | ``Array.emptyWithCapacity =>
    return some ([], .prim .array_empty [])
  | ``Array.usize =>
    return some (← applyConst c lvls args fun vs => .prim (.uint 64 "of_nat") [.prim .array_size vs])
  | ``Array.uget =>
    return some (← applyConst c lvls args fun
      | [xs, i] => .prim .array_get [xs, .prim (.uint 64 "to_nat") [i]]
      | vs => .prim .array_get vs)
  | ``Vector.get =>
    return some (← applyConst c lvls args (.prim .array_get) (skipParam := fun i _ _ => i == 1))
  | ``Char.ofNat | ``Char.ofNatAux =>
    if let some a := args[0]? then
      if let some n := (← normHead a).nat? then
        return some ([], .lit (.char (Char.ofNat n)))
    return some (← applyConst c lvls args (.prim .char_of_nat))
  | ``Char.mk =>
    if let some a := args[0]? then
      if let some n := (← normHead a).nat? then
        return some ([], .lit (.char (Char.ofNat n)))
    return some (← applyConst c lvls args fun vs => .prim .char_of_nat [.prim (.uint 32 "to_nat") vs])
  | ``String.decLE =>
    return some (← applyConst c lvls args fun vs => .prim .bool_not [.prim .string_lt vs.reverse])
  | ``String.isEmpty | ``String.Slice.isEmpty =>
    return some (← applyConst c lvls args fun vs => .prim .string_eq (vs ++ [.lit (.str "")]))
  | ``String.compare =>
    queueFn ``Leanto.Impl.stringCompare (some (← read).self)
    return some (← applyConst ``Leanto.Impl.stringCompare [] args (.call ``Leanto.Impl.stringCompare))
  | ``String.isPrefixOf =>
    queueFn ``Leanto.Impl.stringStartsWith (some (← read).self)
    return some (← applyConst c lvls args fun
      | [p, s] => .call ``Leanto.Impl.stringStartsWith [s, p]
      | vs => .call ``Leanto.Impl.stringStartsWith vs.reverse)
  | ``String.isNat | ``String.toNat? | ``String.isInt | ``String.toInt? =>
    let impl := match c with
      | ``String.isNat => ``Leanto.Impl.stringIsNat
      | ``String.toNat? => ``Leanto.Impl.stringToNat?
      | ``String.isInt => ``Leanto.Impl.stringIsInt
      | _ => ``Leanto.Impl.stringToInt?
    queueFn impl (some (← read).self)
    return some (← applyConst impl [] args (.call impl))
  | ``Array.findSome? | ``Array.findRev? | ``Array.findSomeRev? =>
    let impl := match c with
      | ``Array.findSome? => ``Leanto.Impl.arrayFindSome?
      | ``Array.findRev? => ``Leanto.Impl.arrayFindRev?
      | _ => ``Leanto.Impl.arrayFindSomeRev?
    let target := (← instCall? impl args).getD impl
    queueFn target (some (← read).self)
    return some (← applyConst impl lvls args (.call target))
  | ``List.get?Internal =>
    -- a list held as an array is indexed (`Leanto.Impl.listGet?`, O(1)); where a list is
    -- a chain of cells (`seqKinds`, TypeScript) the library's own walk is Lean's O(k)
    if env.contains ``Leanto.Impl.listGet? && !(← getThe State).seqKinds then
      let impl := ``Leanto.Impl.listGet?
      let target := (← instCall? impl args).getD impl
      queueFn target (some (← read).self)
      return some (← applyConst impl lvls args (.call target))
  | ``Std.HashMap.emptyWithCapacity | ``Std.DHashMap.Raw.mk =>
    let mTy ← tyOfExpr e
    let tmp ← fresh `_m (isTemp := false)
    return some ([.let_ tmp mTy (.prim .map_empty [])], .var tmp)
  | ``Std.HashMap.mk | ``Std.HashSet.mk =>
    let i := if c == ``Std.HashMap.mk then 4 else 3
    let some mExpr := args[i]? | throwError "partial application of `{c}` is not supported"
    return some (← lowerVal mExpr)
  | _ => pure ()
  -- `!` accessors (`List.get!Internal`, `Array.get!Internal`, `Array.eraseIdx!`, `Array.set!`)
  if let some (_, op, isArray) := bangOps.find? (·.1 == c) then
    let msg ← bangMessage c
    let (pre, res) ← applyConst c lvls args fun vs =>
      let (xs, i) := match op, vs with
        | .list_get_bang, [_, xs, i] | _, xs :: i :: _ => (xs, i)
        | _, _ => (.lit .unit, .lit .unit)
      let size := Leanto.IR.Expr.prim (if isArray then .array_size else .list_length) [xs]
      .prim .panic_unless [.prim .nat_lt [i, size], .lit (.str msg), .prim op vs]
    -- ANF-bind non-var `inst` / `xs` / `i` so Go/Java know generic `Inhabited[T]` types,
    -- `panic_unless` never evaluates `xs`/`i` twice, and `Own.lean` tracks owned chains.
    match res with
    | .prim .panic_unless [_, msgE, .prim p vs] =>
      let mut pre := pre
      let bindIf (nm : Name) (tExpr : Expr) (e : Leanto.IR.Expr) (allowLit : Bool) : FnM (List Stmt × Leanto.IR.Expr) := do
        if (e matches .var _) || (allowLit && (e matches .lit _)) then return ([], e)
        let t ← tyOfExpr tExpr
        let v ← fresh nm (isTemp := false)
        return ([.let_ v t e], .var v)
      let (vs', xsE, iE) ← match p, vs with
        | .list_get_bang, [instE, xsE, iE] =>
          if args.size >= 4 then
            let (p0, instE) ← bindIf `inst args[1]! instE false
            let (p1, xsE) ← bindIf `xs args[2]! xsE false
            let (p2, iE) ← bindIf `idx args[3]! iE true
            pre := pre ++ p0 ++ p1 ++ p2
            pure ([instE, xsE, iE], xsE, iE)
          else pure (vs, xsE, iE)
        | _, xsE :: iE :: rest =>
          if args.size >= 3 then
            let (p1, xsE) ← bindIf `xs args[1]! xsE false
            let (p2, iE) ← bindIf `idx args[2]! iE true
            pre := pre ++ p1 ++ p2
            pure (xsE :: iE :: rest, xsE, iE)
          else pure (vs, xsE, iE)
        | _, _ => pure (vs, .lit .unit, .lit .unit)
      let size := Leanto.IR.Expr.prim (if isArray then .array_size else .list_length) [xsE]
      return some (pre, .prim .panic_unless [.prim .nat_lt [iE, size], msgE, .prim p vs'])
    | _ => return some (pre, res)
  -- Order-blind sinks (`HashSet.ofList`, `List.length`, `List.any`, `List.all`, `List.contains`, `List.elem`, `List.isEmpty`)
  if let some sinkPos := orderBlindSinks.lookup c then
    if let some (_, op, _) := setPrims.find? (·.1 == c) then
      if let some k := args[0]? then
        let k ← whnfR k
        unless isValueKey env k do
          throwError "`{c}` on elements of type `{← ppExpr k}` is not supported yet: generated sets compare elements by value"
      -- Lower the collection arg in order-free mode
      if let some collArg := args[sinkPos]? then
        let collNorm ← normHead collArg
        let collHead := collNorm.getAppFn.constName?
        if collHead.any fun h => (iterOps.lookup h).isSome || (orderBlindMaps.lookup h).isSome then
          let (pColl, vColl) ← lowerOrderFreeVal collArg
          let isArr := c == ``Std.HashSet.ofArray
          let vColl := if isArr then .prim .array_to_list [vColl] else vColl
          if c == ``Std.HashSet.ofList then
            return some (pColl, .prim op [vColl])
          else if c == ``Std.HashSet.insertMany then
            if let some setArg := args[5]? then
              let (pSet, vSet) ← lowerVal setArg
              return some (pSet ++ pColl, .prim op [vSet, vColl])
    else if let some op ← typedPrimOf? env c args then
      if ← primInstOk? op args then
        let op' ← boxedOp c args op
        let skipInst (_ : Nat) (d : Expr) (bi : BinderInfo) : Bool :=
          bi.isInstImplicit || d.isAppOf ``BEq || d.isAppOf ``Hashable || d.isAppOf ``Add || d.isAppOf ``Zero
        return some (← applyConst c lvls args (.prim op') (skipParam := skipInst) (orderFreePos? := some sinkPos))
    else if let some op ← primOf? c then
      let op' ← boxedOp c args op
      let (pre, res) ← applyConst c lvls args (fun vs =>
        match op', vs with
        | .list_length, [.prim .list_nil []] | .list_length, [.prim .array_empty []]
        | .array_size, [.prim .list_nil []] | .array_size, [.prim .array_empty []] => .lit (.nat 0)
        | .list_is_empty, [.prim .list_nil []] | .list_is_empty, [.prim .array_empty []] => .lit (.bool true)
        | _, _ => .prim op' vs) (orderFreePos? := some sinkPos)
      return some (pre, res)
  -- Typed primitives (`List.sum`, `List.contains`, `List.elem`, `Array.contains`, `Std.HashMap.*`)
  if let some op ← typedPrimOf? env c args then
    if ← primInstOk? op args then
      return some (← lowerTablePrim c lvls args (← boxedOp c args op))
  -- `UInt<a>.toUInt<b>` width conversions
  if let some (a, b) := uintConv? c then
    return some (← applyConst c lvls args fun vs => .prim (.uint b "of_nat") [.prim (.uint a "to_nat") vs])
  -- Standard primitives (with `_boxed` marks and partial application via `applyConst`)
  if let some op ← primOf? c then
    let op' ← boxedOp c args op
    let (pre, res) ← applyConst c lvls args fun vs =>
      match op', vs with
      | .list_length, [.prim .list_nil []] | .list_length, [.prim .array_empty []]
      | .array_size, [.prim .list_nil []] | .array_size, [.prim .array_empty []] => .lit (.nat 0)
      | .list_is_empty, [.prim .list_nil []] | .list_is_empty, [.prim .array_empty []] => .lit (.bool true)
      | (.uint 8 "of_nat"), [.lit (.nat n)] => .lit (.nat (n % (1 <<< 8)))
      | (.uint 16 "of_nat"), [.lit (.nat n)] => .lit (.nat (n % (1 <<< 16)))
      | (.uint 32 "of_nat"), [.lit (.nat n)] => .lit (.nat (n % (1 <<< 32)))
      | (.uint 64 "of_nat"), [.lit (.nat n)] => .lit (.nat (n % (1 <<< 64)))
      | (.uint 8 "add"), [.lit (.nat a), .lit (.nat b)] => .lit (.nat ((a + b) % (1 <<< 8)))
      | (.uint 16 "add"), [.lit (.nat a), .lit (.nat b)] => .lit (.nat ((a + b) % (1 <<< 16)))
      | (.uint 32 "add"), [.lit (.nat a), .lit (.nat b)] => .lit (.nat ((a + b) % (1 <<< 32)))
      | (.uint 64 "add"), [.lit (.nat a), .lit (.nat b)] => .lit (.nat ((a + b) % (1 <<< 64)))
      | (.uint 8 "sub"), [.lit (.nat a), .lit (.nat b)] => .lit (.nat ((a + (1 <<< 8) - b % (1 <<< 8)) % (1 <<< 8)))
      | (.uint 16 "sub"), [.lit (.nat a), .lit (.nat b)] => .lit (.nat ((a + (1 <<< 16) - b % (1 <<< 16)) % (1 <<< 16)))
      | (.uint 32 "sub"), [.lit (.nat a), .lit (.nat b)] => .lit (.nat ((a + (1 <<< 32) - b % (1 <<< 32)) % (1 <<< 32)))
      | (.uint 64 "sub"), [.lit (.nat a), .lit (.nat b)] => .lit (.nat ((a + (1 <<< 64) - b % (1 <<< 64)) % (1 <<< 64)))
      | (.uint 8 "mul"), [.lit (.nat a), .lit (.nat b)] => .lit (.nat ((a * b) % (1 <<< 8)))
      | (.uint 16 "mul"), [.lit (.nat a), .lit (.nat b)] => .lit (.nat ((a * b) % (1 <<< 16)))
      | (.uint 32 "mul"), [.lit (.nat a), .lit (.nat b)] => .lit (.nat ((a * b) % (1 <<< 32)))
      | (.uint 64 "mul"), [.lit (.nat a), .lit (.nat b)] => .lit (.nat ((a * b) % (1 <<< 64)))
      | _, _ => .prim op' vs
    -- Bind bare/empty polymorphic `init` literals in `foldl`/`foldr` in a typed `let`
    -- so Rust/Go/Python mypy/pyright infer the accumulator's concrete type.
    if op' == .list_foldl || op' == .array_foldl || op' == .list_foldr then
      if let .prim p (fE :: initE :: rest) := res then
        let needsInitBind := match initE with
          | .prim .list_nil _ | .prim .array_empty _ | .prim .map_empty []
          | .prim .option_none [] | .prim .list_cons _ | .prim .array_push _ => true
          | _ => false
        if needsInitBind then
          let initTy ← tyOfExpr e
          let tmp ← fresh `_init (isTemp := false)
          return some (pre ++ [.let_ tmp initTy initE], .prim p (fE :: .var tmp :: rest))
    if let .prim .array_push [arrE, .lambda ps r body] := res then
      let fnTy := Ty.fn (ps.map (·.2)) r
      let tmp ← fresh `_f (isTemp := false)
      return some (pre ++ [.let_ tmp fnTy (.lambda ps r body)], .prim .array_push [arrE, .var tmp])
    return some (pre, res)
  -- `Std.TreeMap` and `Std.TreeSet` (ordered) primitives, and a rejection for the rest
  if let some (_, op, withUnit) := orderedPrims.find? (·.1 == c) then
    return some (← lowerOrderedPrim c lvls args op withUnit)
  if (`Std.TreeMap).isPrefixOf c || (`Std.TreeSet).isPrefixOf c then
    throwError "`{c}` has no native mapping yet; supported on `Std.TreeMap`: `∅`, `insert`, `erase`, `get?`/`m[k]?`, `getD`, `contains`/`∈`, `size`, `isEmpty`, `toList`, `keys`, `values`, `foldl`, `for` loops, `ofList`, `ofArray`, `minKey?`, `maxKey?`, `filter`, `any`, `all`; and on `Std.TreeSet`: the same with `insert`, `toList`, `min?`, `max?` (`get!`/`m[k]!` is not supported yet: use `getD`, or `get?`; docs/design.md §3.3.1)"
  -- `Std.HashSet` primitives and rejections
  if let some (_, op, withUnit) := setPrims.find? (·.1 == c) then
    if let some k := args[0]? then
      let k ← whnfR k
      unless isValueKey env k do
        throwError "`{c}` on elements of type `{← ppExpr k}` is not supported yet: generated sets compare elements by value, so they must be `Nat`, `Int`, `String`, `Char`, `Bool`, `UIntN`, or pairs, structures and enums of those"
    if op == .map_empty then
      let mTy ← tyOfExpr e
      let tmp ← fresh `_m (isTemp := false)
      return some ([.let_ tmp mTy (.prim op [])], .var tmp)
    return some (← lowerTablePrim c lvls args op withUnit)
  if (`Std.HashSet).isPrefixOf c then
    if setOrdered.contains c then
      if (← read).inDo then
        throwError "`{c}` is not supported: its result depends on the order of the entries, which comes from Lean's hash table layout (not reproduced by the generated code). Use `Std.TreeSet` instead, whose `toList` lists the elements in key order (keys `Nat`, `Int`, `String`, `Char`, `Bool` or `UIntN`), or keep a list of the elements alongside the set"
      throwError "`{c}` is not supported: its result depends on the order of the set's elements, which comes from Lean's hash table layout. Use `Std.TreeSet` instead, whose `toList` lists the elements in key order (keys `Nat`, `Int`, `String`, `Char`, `Bool` or `UIntN`), or keep a list of the elements alongside the set, or only use the list in ways that ignore its order (`HashSet.ofList (s.toList.map f)`, `length`, `any`, `all`, `contains`)"
    throwError "`{c}` has no native mapping yet; supported on `Std.HashSet`: `insert`, `contains`/`∈`, `erase`, `size`, `isEmpty`, `emptyWithCapacity`/`\{}`, `∪`, `∩`, `\\`, `filter`, `all`, `any`, `==`, `ofList`, `ofArray`, `insertMany`"
  -- `Std.HashMap` rejections
  if (`Std.HashMap).isPrefixOf c || (`Std.DHashMap).isPrefixOf c then
    if let some k := args[0]? then
      let k ← whnfR k
      unless isValueKey env k do
        throwError "`{c}` on keys of type `{← ppExpr k}` is not supported yet: generated maps compare keys by value, so keys must be `Nat`, `Int`, `String`, `Char`, `Bool`, `UIntN`, or pairs, structures and enums of those"
    if mapOrdered.contains c then
      if (← read).inDo then
        throwError "`{c}` is not supported: its result depends on the order of the entries, which comes from Lean's hash table layout (not reproduced by the generated code). Use `Std.TreeMap` instead, whose `toList` lists the entries in key order (keys `Nat`, `Int`, `String`, `Char`, `Bool` or `UIntN`), or keep a list of the keys alongside the map"
      throwError "`{c}` is not supported: its result depends on the order of the map's entries, which comes from Lean's hash table layout. Use `Std.TreeMap` instead, whose `toList` lists the entries in key order (keys `Nat`, `Int`, `String`, `Char`, `Bool` or `UIntN`), or iterate over a list of the keys (e.g. `peers.map (m.getD · d)`), or only use the list in ways that ignore its order (`HashSet.ofList (m.keys.map f)`, `length`, `any`, `all`, `contains`)"
    throwError "`{c}` has no native mapping yet; supported on `Std.HashMap`: `insert`, `get?`/`m[k]?`, `getD`, `contains`/`∈`, `erase`, `size`, `isEmpty`, `insertIfNew`, `alter` and `modify` (outside `do` blocks), `∪`, `∩`, `\\`, `filter`, `all`, `any`, `ofList`, `ofArray`, `insertMany`"
  if Lean.isExtern env c then
    throwError "`{c}` is implemented natively in Lean (`@[extern]`) and has no leanto primitive yet"
  match env.find? c with
  | some (.ctorInfo cv) =>
    let info ← ensureType cv.induct
    let some (_, flds) := info.ctors.find? (·.1 == c) | throwError "missing ctor info `{c}`"
    let rawCtor := sanitizeField c
    -- Determine target type name (supports `namedTy` `_boxed` type copies when present)
    let mut tn := cv.induct
    if cv.numParams > 0 && args.size >= cv.numParams + cv.numFields then
      try
        if let .named m _ ← tyOfExpr e then tn := m
      catch _ => pure ()
    let suppliedFields := args.size - min args.size cv.numParams
    if suppliedFields < cv.numFields then
      -- Partially applied constructor: eta-expand via `applyConst`
      let fnames := flds.filterMap id
      return some (← applyConst c lvls args fun vs =>
        .construct tn rawCtor (fnames.zip vs))
    let mut pre : List Stmt := []
    let mut fieldExprs : List (String × Leanto.IR.Expr) := []
    for (mf, i) in flds.zipIdx do
      if let some fname := mf then
        if let some a := args[cv.numParams + i]? then
          let (p, v) ← lowerVal a
          pre := pre ++ p
          fieldExprs := fieldExprs ++ [(fname, v)]
    return some (pre, .construct tn rawCtor fieldExprs)
  | some (.defnInfo _) | some (.opaqueInfo _) =>
    -- Plain structure field projection (non-class)
    if let some pinfo := env.getProjectionFnInfo? c then
      if !pinfo.fromClass && args.size >= pinfo.numParams + 1 then
        let sName := pinfo.ctorName.getPrefix
        if sName == ``String.Slice then throwError slicePositionsError
        let (pre, stE) ← lowerVal args[pinfo.numParams]!
        let fieldExpr ← do
          if sName == ``Prod || sName == ``MProd || sName == ``PProd then
            pure (Leanto.IR.Expr.prim (if pinfo.i == 0 then .prod_fst else .prod_snd) [stE])
          else if sName == ``Subtype || sName == ``Fin || sName == ``Array || sName == ``Vector ||
                  sName == ``String.Pos || sName == ``String.Slice.Pos || sName == ``String.Pos.Raw ||
                  sName == ``Std.HashMap || sName == ``Std.HashSet || sName == ``Decidable then
            pure stE
          else if sName == ``Char then
            pure (.prim .char_val [stE])
          else if sName == ``Leanto.Nat53 then
            pure (.prim .n53_to_nat [stE])
          else if sName == ``Leanto.Int53 then
            pure (.prim .i53_to_int [stE])
          else
            let info ← ensureType sName
            let some (_, flds) := info.ctors.head? | throwError "bad struct proj `{c}`"
            let some (some fnm) := flds[pinfo.i]? | throwError "erased field `{c}`"
            pure (.field stE fnm)
        let extraArgs := args.extract (pinfo.numParams + 1) args.size
        if extraArgs.isEmpty then
          return some (pre, fieldExpr)
        let fieldTy ← tyOfExpr (mkAppN fn (args.take (pinfo.numParams + 1)))
        let (preA, vs) ← lowerValueArgs extraArgs
        let res ← applyIrFn fieldExpr fieldTy vs
        return some (pre ++ preA, res)
    let c := match (Lean.Compiler.CSimp.ext.getState env).map.find? c with
      | some entry =>
        let skipCSimp := c == ``WellFounded.fix || c == ``WellFounded.fixF ||
          c == ``Acc.rec || c == ``Acc.ndrec || c == ``Acc.ndrecOn || c == ``Nat.rec ||
          c == ``Thunk.fn || c == ``Array.instDecidableEq || c == ``Array.instDecidableEqEmp ||
          c == ``Array.instDecidableEmpEq || c == ``String.toList || c == ``String.utf8EncodeChar ||
          c == ``String.Slice.Pos.next || c == ``ByteArray.append || c == ``Array.pmap || c == ``Vector.pmap
        if !skipCSimp && env.contains entry.toDeclName then entry.toDeclName else (lookupTrRedirect? env c).getD c
      | none => (lookupTrRedirect? env c).getD c
    -- trial (docs/spikes/minimal-core): a copy per function argument
    if (← getThe State).minimalCore == 1 then
      if let some r ← lowerSpecCall c lvls args (← orderFreeSinkPos? c args) then
        return some r
    let target := (← instCall? c args).getD c
    queueFn target (some (← read).self)
    let specKey := ((← getThe State).insts.find? target).map (·.2) |>.getD #[]
    let skipSpec (i : Nat) (_ : Expr) (_ : BinderInfo) : Bool := (specKey[i]?.join).isSome
    -- An order-blind sink without a native primitive (`List.contains`/`List.elem`
    -- over a non-value element, e.g. pairs) still ignores its collection's order;
    -- lower that collection as an order-free `iterOps` primitive (`map_to_list`,
    -- `map_keys`, …) before falling back to the compiled Lean definition.
    let sinkOF ← orderFreeSinkPos? c args
    let (pre, res) ← applyConst c lvls args (.call target) (skipParam := skipSpec) (orderFreePos? := sinkOF)
    -- Zero-arg generic calls (e.g. `Array.instInhabited`) need a typed `let` so TS/Go/Rust know their type args
    if let .call _ [] := res then
      if !args.isEmpty then
        let rTy ← tyOfExpr e
        let tmp ← fresh `_c (isTemp := false)
        return some (pre ++ [.let_ tmp rTy res], .var tmp)
    -- Bind bare `list_nil` / `array_empty` arguments to self or polymorphic calls in typed `let`s
    if target == (← read).self || args.size > (match res with | .call _ vs => vs.length | _ => args.size) then
      if let .call g vs := res then
        if vs.any (fun | .prim .list_nil [] | .prim .array_empty [] => true | _ => false) then
          let mut pre' := pre
          let mut vs' := []
          let mut valArgs : Array Expr := #[]
          for a in args, i in [0:args.size] do
            if !(skipSpec i a .default) && !(← isErasedArg a) then
              valArgs := valArgs.push a
          for (v, idx) in vs.zipIdx do
            match v with
            | .prim .list_nil [] | .prim .array_empty [] =>
              if let some aExpr := valArgs[idx]? then
                let aTy ← tyOfExpr aExpr
                let tmp ← fresh `_nil (isTemp := false)
                pre' := pre' ++ [.let_ tmp aTy v]
                vs' := vs' ++ [.var tmp]
              else vs' := vs' ++ [v]
            | _ => vs' := vs' ++ [v]
          return some (pre', .call g vs')
    return some (pre, res)
  | some (.inductInfo _) => throwError "types as values are not supported: `{c}`"
  | _ => return none

/-- Lower the `default` value of an `Inhabited α` instance `inst` (for `panic!`). -/
partial def lowerDefaultVal (α inst : Expr) : FnM (List Stmt × Leanto.IR.Expr) := do
  let inst' ← normHead inst
  if inst'.isFVar then
    let (pre, instE) ← lowerVal inst'
    return (pre, .field instE "default")
  -- Try reducing `Inhabited.default α inst`
  let defExpr := mkApp2 (.const ``Inhabited.default [Level.zero]) α inst'
  let reduced ← reduceClassApp defExpr
  if reduced != defExpr && !reduced.isAppOf ``Inhabited.default then
    return ← lowerVal reduced
  let (pre, instE) ← lowerVal inst'
  return (pre, .field instE "default")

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
  if let .letE nm t v body _ := e then
    if ← isErasedType t then
      return ← lowerTo (body.instantiate1 v) dest
    if nm.eraseMacroScopes == `__do_jp then
      let hooks : DoHooks := { normHead := normHead, unfoldMatcher? := unfoldMatcher?, lowerVal := lowerVal, lowerTo := lowerTo }
      let dm ← match ← tyOfExpr e with
        | .except errTy _ => pure (DoMonad.except errTy)
        | .option _ => pure .option
        | _ => pure .id
      return ← lowerDoLet hooks dm none nm t v body dest
    let irT ← ty t
    let vN ← normHead v
    let cidx? := ctorIdxExpr? (← getEnv) vN
    let (pre, vE) ← lowerVal vN
    return ← withLocalDeclD nm t fun x => do
      let vnm ← bindVar x.fvarId! nm irT (isTemp := isTempBinder nm)
      -- Keep typed `let` for `map_empty` so backends know the map's key/value types
      if vE matches .prim .map_empty _ || vE matches .prim (IR.Prim.tmap .empty) _ then
        modify fun s => { s with temps := s.temps.erase vnm }
      if let some ci := cidx? then
        modify fun s => { s with ctorIdxVars := s.ctorIdxVars.insert x.fvarId! ci }
      if vN.consumeMData.isLambda then
        modify fun s => { s with lamVars := s.lamVars.insert x.fvarId! vN }
      let kStmts ← lowerTo (body.instantiate1 x) dest
      return pre ++ (.let_ vnm irT vE :: kStmts)
  if let .app (.lam nm t body _) v := e then
    if ← isErasedType t then
      return ← lowerTo (body.instantiate1 v) dest
    let irT ← ty t
    let vN ← normHead v
    let cidx? := ctorIdxExpr? (← getEnv) vN
    let (pre, vE) ← lowerVal vN
    return ← withLocalDeclD nm t fun x => do
      let vnm ← bindVar x.fvarId! nm irT (isTemp := isTempBinder nm)
      if vE matches .prim .map_empty _ || vE matches .prim (IR.Prim.tmap .empty) _ then
        modify fun s => { s with temps := s.temps.erase vnm }
      if let some ci := cidx? then
        modify fun s => { s with ctorIdxVars := s.ctorIdxVars.insert x.fvarId! ci }
      if vN.consumeMData.isLambda then
        modify fun s => { s with lamVars := s.lamVars.insert x.fvarId! vN }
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
      let lowerDiteBranch (branch : Expr) (prop : Expr) : FnM (List Stmt) := do
        match branch.consumeMData with
        | .lam nm t b _ =>
          withLocalDeclD nm t fun x => lowerTo (b.instantiate1 x) dest
        | _ =>
          withLocalDeclD `h prop fun x => lowerTo (mkApp branch x).headBeta dest
      let tBody ← lowerDiteBranch args[3]! args[1]!
      let fBody ← lowerDiteBranch args[4]! (mkApp (.const ``Not []) args[1]!)
      return pre ++ [.if_ cond tBody fBody]
    if c == ``cond && args.size == 4 then
      let (pre, cond) ← lowerVal args[1]!
      let tS ← lowerTo args[2]! dest
      let fS ← lowerTo args[3]! dest
      return pre ++ [.if_ cond tS fS]
    if (c == ``Bool.and || c == ``and || c == ``Bool.or || c == ``or) && args.size == 2 then
      let isAnd := c == ``Bool.and || c == ``and
      let (preA, va) ← lowerVal args[0]!
      let rhsStmts ← lowerTo args[1]! dest
      -- a self call on the right stays a tail call (`if a then return f(…)
      -- else return false`, as Lean's `and` is a `match`): the self tail
      -- call loop (Leanto/TailLoop.lean) takes it
      let ctx ← read
      let selfTail := match rhsStmts with
        | [.return_ (.call g _)] => g == ctx.self && !ctx.inLambda
        | _ => false
      match dest, rhsStmts with
      | .ret, [.return_ vb] =>
        if selfTail then
          let tS := if isAnd then rhsStmts else deliver dest (.lit (.bool true))
          let fS := if isAnd then deliver dest (.lit (.bool false)) else rhsStmts
          return preA ++ [.if_ va tS fS]
        return preA ++ [.return_ (.prim (if isAnd then .bool_and else .bool_or) [va, vb])]
      | .assign n [], [.assign [(n', vb)]] =>
        if n == n' then
          return preA ++ [.assign [(n, .prim (if isAnd then .bool_and else .bool_or) [va, vb])]]
        else
          let tS := if isAnd then rhsStmts else deliver dest (.lit (.bool true))
          let fS := if isAnd then deliver dest (.lit (.bool false)) else rhsStmts
          return preA ++ [.if_ va tS fS]
      | _, _ =>
        let tS := if isAnd then rhsStmts else deliver dest (.lit (.bool true))
        let fS := if isAnd then deliver dest (.lit (.bool false)) else rhsStmts
        return preA ++ [.if_ va tS fS]
    let hooks : DoHooks := { normHead := normHead, unfoldMatcher? := unfoldMatcher?, lowerVal := lowerVal, lowerTo := lowerTo }
    if c == ``Bind.bind && args.size == 6 then
      if let some dm ← detectMonad args[0]! then
        return ← lowerBind hooks dm args[2]! args[4]! args[5]! dest
    if c == ``SeqRight.seqRight && args.size == 6 then
      if let some dm ← detectMonad args[0]! then
        return ← lowerSeqRight hooks dm args[2]! args[4]! args[5]! dest
    if c == ``ForIn.forIn && args.size == 8 then
      if let some dm ← detectMonad args[0]! then
        return ← lowerForIn hooks dm args[2]! args[4]! args[5]! args[6]! args[7]! dest
    if c == ``ForIn'.forIn' && args.size == 9 then
      if let some dm ← detectMonad args[0]! then
        return ← lowerForIn' hooks dm args[2]! args[5]! args[6]! args[7]! args[8]! dest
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

partial def lowerCasesOn (c : Name) (args : Array Expr) (dest : Dest) : FnM (List Stmt) :=
  lowerCasesOnWith c args (fun body => lowerTo body dest)

/-- Lower `T.casesOn` or non-recursive `T.rec` (including nested/mutual inductives
with multiple motives and minor premises), running `cont` on each branch body. -/
partial def lowerCasesOnWith (c : Name) (args : Array Expr) (cont : Expr → FnM (List Stmt)) : FnM (List Stmt) := do
  let env ← getEnv
  let recVal? := match env.find? c with | some (.recInfo rv) => some rv | _ => none
  let isRec := recVal?.isSome
  let indName := c.getPrefix
  let splitArgs (numParams nCtors : Nat) : Expr × Array Expr × Array Expr :=
    match recVal? with
    | some rv =>
      let firstMinor := rv.getFirstMinorIdx
      let majorIdx := rv.getMajorIdx
      let alts := args.extract firstMinor (firstMinor + nCtors)
      let scrut := args[majorIdx]!
      let extra := args.extract (majorIdx + 1) args.size
      (scrut, alts, extra)
    | none =>
      let scrut := args[numParams + 1]!
      let alts := args.extract (numParams + 2) (numParams + 2 + nCtors)
      let extra := args.extract (numParams + 2 + nCtors) args.size
      (scrut, alts, extra)
  -- Exact count of inductive hypothesis binders for the `i`-th minor of `rv`
  let minorNIh (i nFields : Nat) : Nat :=
    match recVal? with
    | none => 0
    | some rv => Id.run do
      let mut t := rv.type
      let skip := rv.numParams + rv.numMotives + i
      for _ in [0:skip] do
        match t with | .forallE _ _ b _ => t := b | _ => return 0
      match t with
      | .forallE _ minorTy _ _ =>
        let mut ar := 0
        let mut m := minorTy
        while true do
          match m with | .forallE _ _ b _ => ar := ar + 1; m := b | _ => break
        return ar - nFields
      | _ => return 0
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
  let bindScrut (pre : List Stmt) (scV : Leanto.IR.Expr) (scTy : Ty) : FnM (List Stmt × Leanto.IR.Expr) := do
    match scV with
    | .var _ => return (pre, scV)
    | _ =>
      let nm ← fresh `scrut (isTemp := false)
      return (pre ++ [.let_ nm scTy scV], .var nm)
  match indName with
  | ``Unit | ``PUnit =>
    let (_, alts, extra) := splitArgs 0 1
    cont (← finishArm alts[0]! 0 extra)
  | ``Bool =>
    let (scrut, alts, extra) := splitArgs 0 2
    let (pre, cond) ← lowerVal scrut
    let fBody ← cont (← finishArm alts[0]! 0 extra)
    let tBody ← cont (← finishArm alts[1]! 0 extra)
    return pre ++ [.if_ cond tBody fBody]
  | ``Nat =>
    let (scrut, alts, extra) := splitArgs 0 2
    let (pre, scV) ← lowerVal scrut
    let (pre, scV) ← bindScrut pre scV .nat
    let zS ← cont (← finishArm alts[0]! 0 extra)
    let sArm := alts[1]!.consumeMData
    let sS ← match sArm with
      | .lam nm t b _ =>
        withLocalDeclD nm t fun x => do
          let vnm ← bindVar x.fvarId! nm .nat
          let body ← finishArm (b.instantiate1 x) (minorNIh 1 1) extra
          let rest ← cont body
          pure (.let_ vnm .nat (.prim .nat_sub [scV, .lit (.nat 1)]) :: rest)
      | _ => cont (← finishArm (mkApp sArm (.lit (.natVal 0))) (minorNIh 1 1) extra)
    return pre ++ [.if_ (.prim .nat_eq [scV, .lit (.nat 0)]) zS sS]
  | ``Int =>
    let (scrut, alts, extra) := splitArgs 0 2
    let (pre, scV) ← lowerVal scrut
    let (pre, scV) ← bindScrut pre scV .int
    let side (arm : Expr) (val : Leanto.IR.Expr) : FnM (List Stmt) := do
      match arm.consumeMData with
      | .lam nm t b _ =>
        withLocalDeclD nm t fun x => do
          let vnm ← bindVar x.fvarId! nm .nat
          let body ← finishArm (b.instantiate1 x) 0 extra
          let rest ← cont body
          if (Leanto.IR.countBlock none {} rest).contains vnm then
            return .let_ vnm .nat val :: rest
          else
            return rest
      | _ => cont (← finishArm (mkApp arm (.lit (.natVal 0))) 0 extra)
    let nonNeg ← side alts[0]! (.prim .int_to_nat [scV])
    let neg ← side alts[1]! (.prim .int_to_nat [.prim .int_sub [.prim .int_neg [scV], .lit (.nat 1)]])
    return pre ++ [.if_ (.prim .int_le [.lit (.nat 0), scV]) nonNeg neg]
  | ``Option =>
    let aTyExpr := args[0]!
    let aTy ← ty aTyExpr
    let (scrut, alts, extra) := splitArgs 1 2
    let (pre, scV) ← lowerVal scrut
    let (pre, scV) ← bindScrut pre scV (.option aTy)
    let nS ← cont (← finishArm alts[0]! 0 extra)
    let (xnm, sS) ← peelOneBinderWith alts[1]! aTyExpr aTy (minorNIh 1 1) extra cont
    return pre ++ [.match_ scV (.option aTy) [.mk "none" [] nS, .mk "some" [("val", xnm)] sS] none]
  | ``List =>
    let aTyExpr := args[0]!
    let aTy ← ty aTyExpr
    let listTyExpr := mkApp (.const ``List [.zero]) aTyExpr
    let (scrut, alts, extra) := splitArgs 1 2
    let (pre, scV) ← lowerVal scrut
    let (pre, scV) ← bindScrut pre scV (.list aTy)
    let nS ← cont (← finishArm alts[0]! 0 extra)
    let (hnm, tnm, cS) ← peelTwoBindersWith alts[1]! aTyExpr aTy listTyExpr (.list aTy) (minorNIh 1 2) extra cont
    return pre ++ [.match_ scV (.list aTy) [.mk "nil" [] nS, .mk "cons" [("head", hnm), ("tail", tnm)] cS] none]
  | ``Except =>
    let eTyExpr := args[0]!; let aTyExpr := args[1]!
    let eTy ← ty eTyExpr; let aTy ← ty aTyExpr
    let (scrut, alts, extra) := splitArgs 2 2
    let (pre, scV) ← lowerVal scrut
    let (pre, scV) ← bindScrut pre scV (.except eTy aTy)
    let (enm, eS) ← peelOneBinderWith alts[0]! eTyExpr eTy (minorNIh 0 1) extra cont
    let (anm, oS) ← peelOneBinderWith alts[1]! aTyExpr aTy (minorNIh 1 1) extra cont
    return pre ++ [.match_ scV (.except eTy aTy) [.mk "error" [("error", enm)] eS, .mk "ok" [("ok", anm)] oS] none]
  | ``Prod | ``MProd | ``PProd =>
    let aTyExpr := args[0]!; let bTyExpr := args[1]!
    let (scrut, alts, extra) := splitArgs 2 1
    let (pre, scV) ← lowerVal scrut
    let aErased ← isErasedType aTyExpr
    let bErased ← isErasedType bTyExpr
    if !aErased && !bErased then
      let aTy ← ty aTyExpr; let bTy ← ty bTyExpr
      let (pre, scV) ← bindScrut pre scV (.prod aTy bTy)
      let (anm, bnm, bodyS) ← peelTwoBindersWith alts[0]! aTyExpr aTy bTyExpr bTy (minorNIh 0 2) extra cont
      let used := Leanto.IR.countBlock none {} bodyS
      let mut lets : List Stmt := []
      if used.contains anm then lets := lets ++ [.let_ anm aTy (.prim .prod_fst [scV])]
      if used.contains bnm then lets := lets ++ [.let_ bnm bTy (.prim .prod_snd [scV])]
      return pre ++ lets ++ bodyS
    else
      -- `PProd` where one component is a `Prop` (erased)
      match alts[0]!.consumeMData with
      | .lam n1 t1 (.lam n2 t2 b _) _ =>
        withLocalDeclD n1 t1 fun x1 =>
          withLocalDeclD n2 t2 fun x2 => do
            let mut lets : List Stmt := []
            if !aErased then
              let aTy ← ty aTyExpr
              let v1 ← bindVar x1.fvarId! n1 aTy
              lets := lets ++ [.let_ v1 aTy (.prim .prod_fst [scV])]
            if !bErased then
              let bTy ← ty bTyExpr
              let v2 ← bindVar x2.fvarId! n2 bTy
              lets := lets ++ [.let_ v2 bTy (.prim .prod_snd [scV])]
            let body ← finishArm ((b.instantiate1 x2).instantiate1 x1) (minorNIh 0 2) extra
            return pre ++ lets ++ (← cont body)
      | _ => cont (← finishArm alts[0]! (minorNIh 0 2) extra)
  | ``Decidable | ``Subtype | ``Fin | ``Vector | ``String.Pos | ``String.Slice.Pos | ``Char | ``Leanto.Nat53 | ``Leanto.Int53 =>
    let numP := match indName with
      | ``Decidable | ``Fin | ``String.Pos | ``String.Slice.Pos => 1
      | ``Subtype | ``Vector => 2
      | _ => 0
    let (scrut, alts, extra) := splitArgs numP 1
    let (pre, scV) ← lowerVal scrut
    let (valExpr, valTy, valTyExpr) ← match indName with
      | ``Decidable => pure (scV, Ty.bool, mkConst ``Bool [])
      | ``Char => pure (Leanto.IR.Expr.prim .char_val [scV], Ty.uint 32, mkConst ``UInt32 [])
      | ``Leanto.Nat53 => pure (.prim .n53_to_nat [scV], Ty.nat, mkConst ``Nat [])
      | ``Leanto.Int53 => pure (.prim .i53_to_int [scV], Ty.int, mkConst ``Int [])
      | _ => pure (scV, ← tyOfExpr scrut, ← inferType scrut)
    -- Two fields: `(val, proof)` — bind `val`, erase `proof`
    let (vnm, bodyS) ← peelValAndProofWith alts[0]! valTyExpr valTy (minorNIh 0 2) extra cont
    let used := Leanto.IR.countBlock none {} bodyS
    if used.contains vnm then
      return pre ++ [.let_ vnm valTy valExpr] ++ bodyS
    else
      return pre ++ bodyS
  | ``Array | ``String.Pos.Raw =>
    let numP := if indName == ``Array then 1 else 0
    let (scrut, alts, extra) := splitArgs numP 1
    let (pre, scV) ← lowerVal scrut
    let scTyExpr ← inferType scrut
    let scTy ← ty scTyExpr
    let (vnm, bodyS) ← peelOneBinderWith alts[0]! scTyExpr scTy (minorNIh 0 1) extra cont
    let used := Leanto.IR.countBlock none {} bodyS
    if used.contains vnm then
      return pre ++ [.let_ vnm scTy scV] ++ bodyS
    else
      return pre ++ bodyS
  | _ =>
    if indName == ``String.Slice then throwError slicePositionsError
    let info ← ensureType indName
    let nCtors := info.ctors.length
    let (scrut, alts, extra) := splitArgs info.numParams nCtors
    let (pre, scV) ← lowerVal scrut
    let scTy ← tyOfExpr scrut
    let (pre, scV) ← bindScrut pre scV scTy
    if info.isStruct then
      let (_, flds) := info.ctors.head!
      let (binds, bodyS) ← peelStructBindersWith alts[0]! flds scV (minorNIh 0 flds.length) extra cont
      return pre ++ binds ++ bodyS
    else
      let mut arms : List Arm := []
      for ((cname, flds), i) in info.ctors.zipIdx do
        let rawCtor := sanitizeField cname
        let nIh := minorNIh i flds.length
        let (bs, bS) ← peelCtorBindersWith alts[i]! flds nIh extra cont
        arms := arms ++ [.mk rawCtor bs bS]
      return pre ++ [.match_ scV scTy arms none]

partial def peelValAndProofWith (arm : Expr) (tExpr : Expr) (t : Ty) (nIh : Nat) (extra : Array Expr)
    (cont : Expr → FnM (List Stmt)) : FnM (String × List Stmt) := do
  match arm.consumeMData with
  | .lam nm fTy body _ =>
    withLocalDeclD nm fTy fun x => do
      let vnm ← bindVar x.fvarId! nm t
      let afterVal := body.instantiate1 x
      match afterVal.consumeMData with
      | .lam pnm pTy pbody _ =>
        withLocalDeclD pnm pTy fun px => do
          let mut cur := (pbody.instantiate1 px).consumeMData
          for _ in [0:nIh] do
            match cur with
            | .lam _ _ b _ => cur := b.instantiate1 (.const ``Unit.unit [])
            | _ => break
          return (vnm, ← cont (mkAppN cur extra).headBeta)
      | _ =>
        let mut cur := afterVal.consumeMData
        for _ in [0:nIh] do
          match cur with
          | .lam _ _ b _ => cur := b.instantiate1 (.const ``Unit.unit [])
          | _ => break
        return (vnm, ← cont (mkAppN cur extra).headBeta)
  | _ =>
    withLocalDeclD `v tExpr fun x => do
      let vnm ← bindVar x.fvarId! `v t
      return (vnm, ← cont (mkAppN (mkApp2 arm x (.const ``Unit.unit [])) extra).headBeta)

partial def peelOneBinderWith (arm : Expr) (tExpr : Expr) (t : Ty) (nIh : Nat) (extra : Array Expr)
    (cont : Expr → FnM (List Stmt)) : FnM (String × List Stmt) := do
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
    let body ← cont (mkAppN cur extra).headBeta
    return (vnm, body)

partial def peelTwoBindersWith (arm : Expr) (t1E : Expr) (t1 : Ty) (t2E : Expr) (t2 : Ty) (nIh : Nat)
    (extra : Array Expr) (cont : Expr → FnM (List Stmt)) : FnM (String × String × List Stmt) := do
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
      let body ← cont (mkAppN cur extra).headBeta
      return (v1, v2, body)

partial def peelStructBindersWith (arm : Expr) (flds : List (Option String)) (scV : Leanto.IR.Expr)
    (nIh : Nat) (extra : Array Expr) (cont : Expr → FnM (List Stmt)) : FnM (List Stmt × List Stmt) := do
  let rec go (cur : Expr) (rest : List (Option String)) (binds : List Stmt) : FnM (List Stmt × List Stmt) := do
    match rest, cur.consumeMData with
    | [], e =>
      let mut cur := e.consumeMData
      for _ in [0:nIh] do
        match cur with
        | .lam _ _ b _ => cur := b.instantiate1 (.const ``Unit.unit [])
        | _ => break
      let bodyS ← cont (mkAppN cur extra).headBeta
      let used := Leanto.IR.countBlock none {} bodyS
      let binds := binds.filter fun
        | .let_ nm _ _ => used.contains nm
        | _ => true
      return (binds, bodyS)
    | none :: rs, .lam nm fTy b _ =>
      withLocalDeclD nm fTy fun x => go (b.instantiate1 x) rs binds
    | some fname :: rs, .lam nm fTy b _ =>
      let irT ← ty fTy
      withLocalDeclD nm fTy fun x => do
        let vnm ← bindVar x.fvarId! nm irT
        go (b.instantiate1 x) rs (binds ++ [.let_ vnm irT (.field scV fname)])
    | _, e => return (binds, ← cont (mkAppN e extra).headBeta)
  go arm flds []

partial def peelCtorBindersWith (arm : Expr) (flds : List (Option String)) (nIh : Nat) (extra : Array Expr)
    (cont : Expr → FnM (List Stmt)) : FnM (List (String × String) × List Stmt) := do
  let rec go (cur : Expr) (rest : List (Option String)) (bs : List (String × String)) :
      FnM (List (String × String) × List Stmt) := do
    match rest, cur.consumeMData with
    | [], e =>
      let mut cur := e.consumeMData
      for _ in [0:nIh] do
        match cur with
        | .lam _ _ b _ => cur := b.instantiate1 (.const ``Unit.unit [])
        | _ => break
      return (bs, ← cont (mkAppN cur extra).headBeta)
    | none :: rs, .lam nm fTy b _ =>
      withLocalDeclD nm fTy fun x => go (b.instantiate1 x) rs bs
    | some fname :: rs, .lam nm fTy b _ =>
      let irT ← ty fTy
      withLocalDeclD nm fTy fun x => do
        let vnm ← bindVar x.fvarId! nm irT
        go (b.instantiate1 x) rs (bs ++ [(fname, vnm)])
    | _, e => return (bs, ← cont (mkAppN e extra).headBeta)
  go arm flds []

end

/-! ## Function-level metadata helpers (`erasedRequirements`, `curriedArity`, `unnamedParams`) -/

/-- Hypotheses and refined parameter types (`Fin n`, `Subtype`) of `n`, pretty-printed. -/
def erasedRequirements (n : Name) : MetaM (List String) := do
  let some ci := (← getEnv).find? n | return []
  try
    forallTelescope ci.type fun xs _ => do
      let mut out := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        if d.binderInfo.isInstImplicit then continue
        let t ← instantiateMVars d.type
        let refined := t.isAppOf ``Fin || t.isAppOf ``Subtype
        if (← isProp t) || refined then
          out := out.push s!"{d.userName.eraseMacroScopes} : {← ppExpr t}"
      return out.toList
  catch _ => return []

/-- How many trailing value parameters of `n` are in its result arrow type and bound
by an explicit `fun` in its body (`def adder (k : Nat) : Nat → Nat := fun x => x + k`). -/
def curriedArity (n : Name) : MetaM Nat := do
  let some ci := (← getEnv).find? n | return 0
  try
    forallTelescope ci.type fun xs _ => do
      let mut k := 0
      for x in xs.reverse do
        let d ← x.fvarId!.getDecl
        let arrow := d.userName.hasMacroScopes && (extractMacroScopes d.userName).ctx == `_internal
        if !arrow then break
        let t ← instantiateMVars d.type
        if !d.binderInfo.isExplicit || (← isProp t) || t.isSort || (t.isForall && t.getForallBody.isSort) then
          return 0
        k := k + 1
      if k == 0 then return 0
      let some v := ci.value? | return 0
      let rec lams (e : Expr) (acc : Array Name) : Array Name := match e with
        | .lam b _ body _ => lams body (acc.push b)
        | .mdata _ e => lams e acc
        | _ => acc
      let names := lams v #[]
      if names.size < xs.size then return 0
      if (names.extract (xs.size - k) xs.size).any (·.hasMacroScopes) then return 0
      return k
  catch _ => return 0

/-- Which of `n`'s parameters were not named in source (`x✝` from pattern-matching defs). -/
def unnamedParams (n : Name) : CoreM (Array Bool) := do
  let some v := ((← getEnv).find? n).bind (·.value?) | return #[]
  let rec lams (e : Expr) (acc : Array Bool) : Array Bool := match e with
    | .lam b _ body _ => lams body (acc.push b.hasMacroScopes)
    | .mdata _ e => lams e acc
    | _ => acc
  return lams v #[]

/-- Name an unnamed parameter after its user-defined type (`event`, not `x`). -/
def paramBinder (binder : Name) (t : Ty) (unnamed : Bool) : CoreM Name := do
  let anon := unnamed || match binder.eraseMacroScopes with
    | .num (.str .anonymous "x") _ => true
    | _ => binder.hasMacroScopes && localBase binder == "x"
  unless anon do return binder
  let .named c _ := t | return binder
  if let some idx := (← getEnv).getModuleIdxFor? c then
    let mod := (← getEnv).header.moduleNames[idx.toNat]!
    if [`Init, `Std, `Lean, `Lake, `Leanto].contains mod.getRoot then return binder
  let .str _ s := c.eraseMacroScopes | return binder
  match s.toList with
  | h :: t => if h.isAlpha then return Name.mkSimple (String.ofList (h.toLower :: t)) else return binder
  | [] => return binder

/-- Eta-expand `fnExpr` so it has at least `targetArity` leading lambdas (matching `applyConst`). -/
partial def etaExpandFnExpr (targetArity : Nat) (fnExpr : Expr) : MetaM Expr := do
  lambdaTelescope fnExpr fun xs body => do
    if xs.size >= targetArity then return fnExpr
    let bodyTy ← inferType body
    let rem := targetArity - xs.size
    forallBoundedTelescope bodyTy (some rem) fun extraXs _ => do
      mkLambdaFVars (xs ++ extraXs) (mkAppN body extraXs)

/-- Instantiate universe level params of `ci` to concrete levels (`Level.one` for `Sort u`,
`Level.zero` for `Type u`), used when substituting concrete `Type 0` shapes into `_boxed` copies. -/
def concreteLevelsFor (ci : ConstantInfo) : List Level :=
  let sortParams : List Name := Id.run do
    let mut ps := []
    let mut e := ci.type
    while true do
      match e with
      | .forallE _ (.sort (.param u)) b _ => ps := u :: ps; e := b
      | .forallE _ _ b _ => e := b
      | _ => break
    return ps
  ci.levelParams.map fun u => if sortParams.contains u then Level.one else Level.zero

/-! ## Top-level function lowering (`lowerFn`) -/

private partial def stmtAssignsVar (v : String) : Stmt → Bool
  | .assign ts => ts.any (·.1 == v)
  | .if_ _ t e => t.any (stmtAssignsVar v) || e.any (stmtAssignsVar v)
  | .match_ _ _ arms d =>
    arms.any (fun | .mk _ _ ab => ab.any (stmtAssignsVar v)) || (d.map (·.any (stmtAssignsVar v))).getD false
  | .loop b => b.any (stmtAssignsVar v)
  | _ => false

private partial def substFieldExpr (base field rep : String) : Leanto.IR.Expr → Leanto.IR.Expr
  | .field (.var b) f => if b == base && f == field then .var rep else .field (.var b) f
  | .field e f => .field (substFieldExpr base field rep e) f
  | .call fn as => .call fn (as.map (substFieldExpr base field rep))
  | .prim op as => .prim op (as.map (substFieldExpr base field rep))
  | .apply fn as => .apply (substFieldExpr base field rep fn) (as.map (substFieldExpr base field rep))
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, substFieldExpr base field rep e))
  | .lambda ps r b =>
    if ps.any (fun (p, _) => p == base || p == rep) then .lambda ps r b
    else .lambda ps r (Leanto.IR.mapExprs (substFieldExpr base field rep) b)
  | e => e

/-- Inside the `cons head tail` arm of `match xs with | cons head tail => body`,
replace `list_cons head tail` (emitted by Lean's fallback pattern arms like
`| ' ' :: t => ... | xs => xs`) with `xs` on paths before `xs`/`head`/`tail` are
reassigned, so `cursorize` produces an O(1) slice (`list_drop xs i`) instead of
re-copying `[head, *xs.drop(i + 1)]` (fixes O(n²) in `perf.parserRest`). -/
private partial def reuseConsExpr (scVar hnm tnm : String) : Leanto.IR.Expr → Leanto.IR.Expr
  | .prim .list_cons [.var h, .var t] =>
    if h == hnm && t == tnm then .var scVar else .prim .list_cons [.var h, .var t]
  | .prim op as => .prim op (as.map (reuseConsExpr scVar hnm tnm))
  | .call fn as => .call fn (as.map (reuseConsExpr scVar hnm tnm))
  | .apply fn as => .apply (reuseConsExpr scVar hnm tnm fn) (as.map (reuseConsExpr scVar hnm tnm))
  | .field e f => .field (reuseConsExpr scVar hnm tnm e) f
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, reuseConsExpr scVar hnm tnm e))
  | e => e

private partial def reuseConsScrut (scVar hnm tnm : String) : List Stmt → List Stmt
  | [] => []
  | .let_ n t e :: rest => .let_ n t (reuseConsExpr scVar hnm tnm e) :: reuseConsScrut scVar hnm tnm rest
  | .var_ n t e :: rest => .var_ n t (reuseConsExpr scVar hnm tnm e) :: reuseConsScrut scVar hnm tnm rest
  | .return_ e :: rest => .return_ (reuseConsExpr scVar hnm tnm e) :: rest
  | .assign ts :: rest =>
    let ts' := ts.map fun (n, e) => (n, reuseConsExpr scVar hnm tnm e)
    let clobbers := ts.any fun (n, _) => n == scVar || n == hnm || n == tnm
    .assign ts' :: (if clobbers then rest else reuseConsScrut scVar hnm tnm rest)
  | .if_ c t e :: rest =>
    let clobbers := t.any (stmtAssignsVar scVar) || e.any (stmtAssignsVar scVar)
    .if_ (reuseConsExpr scVar hnm tnm c) (reuseConsScrut scVar hnm tnm t) (reuseConsScrut scVar hnm tnm e) ::
      (if clobbers then rest else reuseConsScrut scVar hnm tnm rest)
  | .match_ sc ty arms d :: rest =>
    let clobbers := arms.any (fun | .mk _ _ ab => ab.any (stmtAssignsVar scVar)) ||
      (d.map (·.any (stmtAssignsVar scVar))).getD false
    .match_ (reuseConsExpr scVar hnm tnm sc) ty
      (arms.map fun | .mk c bs ab => .mk c bs (reuseConsScrut scVar hnm tnm ab))
      (d.map (reuseConsScrut scVar hnm tnm)) ::
      (if clobbers then rest else reuseConsScrut scVar hnm tnm rest)
  | .loop b :: rest =>
    if b.any (stmtAssignsVar scVar) then .loop b :: rest
    else .loop (reuseConsScrut scVar hnm tnm b) :: reuseConsScrut scVar hnm tnm rest
  | st :: rest => st :: reuseConsScrut scVar hnm tnm rest

private partial def reuseListCons : List Stmt → List Stmt
  | [] => []
  | .match_ (.var scVar) ty arms d :: rest =>
    let arms' := arms.map fun
      | .mk "cons" [("head", hnm), ("tail", tnm)] ab =>
        .mk "cons" [("head", hnm), ("tail", tnm)] (reuseListCons (reuseConsScrut scVar hnm tnm ab))
      | .mk c bs ab => .mk c bs (reuseListCons ab)
    .match_ (.var scVar) ty arms' (d.map reuseListCons) :: reuseListCons rest
  | .match_ sc ty arms d :: rest =>
    .match_ sc ty (arms.map fun | .mk c bs ab => .mk c bs (reuseListCons ab)) (d.map reuseListCons) :: reuseListCons rest
  | .if_ c t e :: rest => .if_ c (reuseListCons t) (reuseListCons e) :: reuseListCons rest
  | .loop b :: rest => .loop (reuseListCons b) :: reuseListCons rest
  | st :: rest => st :: reuseListCons rest

/-- Common-subexpression reuse for `let x := base.field` (from Lean's struct update
`let __src := b.st; { __src with log := b.st.log.push i }`), rewriting later `base.field`
reads to `x` so `Leanto.IR.Own` sees no alias between `x` and `base.field`. -/
private partial def cseFieldLets : List Stmt → List Stmt
  | [] => []
  | .let_ x t (.field (.var base) f) :: rest =>
    let rest' :=
      if base == x || rest.any (stmtAssignsVar base) then rest
      else Leanto.IR.mapExprs (substFieldExpr base f x) rest
    .let_ x t (.field (.var base) f) :: cseFieldLets rest'
  | .if_ c t e :: rest => .if_ c (cseFieldLets t) (cseFieldLets e) :: cseFieldLets rest
  | .match_ sc ty arms d :: rest =>
    .match_ sc ty (arms.map fun | .mk c bs ab => .mk c bs (cseFieldLets ab)) (d.map cseFieldLets) :: cseFieldLets rest
  | .loop b :: rest => .loop (cseFieldLets b) :: cseFieldLets rest
  | st :: rest => st :: cseFieldLets rest

/-- The hash table (`Std.HashMap`, `HashSet`, `DHashMap`) that constant `c`
works on, for messages, and its specificity rank (3 for an operation, 2 for a
constructor, 0 for an internal). -/
private def hashTableOf? (c : Name) : Option (String × Nat) :=
  if c == ``Std.HashSet then some ("`Std.HashSet`", 1)
  else if c == ``Std.HashMap then some ("`Std.HashMap`", 1)
  else if c == ``Std.HashSet.mk then some ("`Std.HashSet`", 2)
  else if c == ``Std.HashMap.mk then some ("`Std.HashMap`", 2)
  else if (`Std.HashSet).isPrefixOf c || (`Std.HashMap).isPrefixOf c then
    if c.getString!.startsWith "inst" then none else some (s!"`{c}`", 3)
  else if (`Std.DHashMap).isPrefixOf c then some ("`Std.HashMap`", 0)
  else none

/-- Pre-check every hash table type and operation in `body` so local tables
(built from `∅` or `emptyWithCapacity`, or with a local `let` `BEq` instance)
report the innermost/most-specific operation that best names what the user wrote. -/
private partial def checkTableKeys (body : Expr) : FnM Unit := do
  let (_, errs) ← (walk {} body).run #[]
  let best := errs.foldl (init := none) fun acc (p, m) =>
    match acc with
    | some (q, _) => if p > q then some (p, m) else acc
    | none => some (p, m)
  if let some (_, m) := best then throwError m
where
  check (what : String) (rank : Nat) (k : Expr) (inst? : Option Expr) :
      StateT (Array (Nat × MessageData)) FnM Unit := do
    let k ← whnfR k
    if k.hasFVar || k.hasLooseBVars || !isValueKey (← getEnv) k then return
    if let some m ← keyBEqError? what k inst? then
      modify (·.push (rank, m))
  checkTy (t : Expr) : StateT (Array (Nat × MessageData)) FnM Unit := do
    let found := t.find? fun e => match e.getAppFn.constName? with
      | some n => n == ``Std.HashMap || n == ``Std.HashSet || n == ``Std.DHashMap || n == ``Std.DHashMap.Raw
      | none => false
    let some e := found | return
    let some k := e.getAppArgs[0]? | return
    let what := if e.isAppOf ``Std.HashSet then "`Std.HashSet`" else "`Std.HashMap`"
    let rank := if e.isAppOf ``Std.HashSet || e.isAppOf ``Std.HashMap then 1 else 0
    check what rank k none
  walk (beqEnv : Std.HashMap FVarId Expr) (e : Expr) : StateT (Array (Nat × MessageData)) FnM Unit := do
    match e with
    | .mdata _ inner | .proj _ _ inner => walk beqEnv inner
    | .letE nm t v b _ =>
      checkTy t
      walk beqEnv v
      withLocalDeclD nm t fun x => do
        let beqEnv' := if t.consumeMData.isAppOf ``BEq then beqEnv.insert x.fvarId! v else beqEnv
        walk beqEnv' (b.instantiate1 x)
    | .app (.lam nm t b _) v =>
      checkTy t
      walk beqEnv v
      withLocalDeclD nm t fun x => do
        let beqEnv' := if t.consumeMData.isAppOf ``BEq then beqEnv.insert x.fvarId! v else beqEnv
        walk beqEnv' (b.instantiate1 x)
    | .lam nm t b _ =>
      checkTy t
      withLocalDeclD nm t fun x => walk beqEnv (b.instantiate1 x)
    | .app .. =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      if !fn.isConst then walk beqEnv fn
      for a in args do
        walk beqEnv a
      if let some c := fn.constName? then
        if let some (what, rank) := hashTableOf? c then
          let env ← getEnv
          if let some ci := env.find? c then
            let mut tyWalk := ci.type.instantiateLevelParams ci.levelParams fn.constLevels!
            for a in args do
              match tyWalk with
              | .forallE _ d b _ =>
                if d.isAppOf ``BEq then
                  if let some k := args[0]? then
                    let inst := match a.consumeMData with
                      | .fvar id => beqEnv[id]?.getD a
                      | _ => a
                    check what rank k (some inst)
                tyWalk := b.instantiate1 a
              | _ => break
    | _ => pure ()

/-- Walk the leading lambdas of `fnExpr`, substituting `key[i]` directly when present,
then lower the body to a `FnDecl`. -/
partial def walkFnParams (n src : Name) (exported hasInst noLoop plain : Bool)
    (unnamed : Array Bool) (xtps : List String) (key : Array (Option Expr))
    (cur : Expr) (i : Nat) (tps : List String) (vps : List (String × Ty)) :
    FnM (FnDecl × Std.HashMap String Ty) := do
  -- (minimal-core trial) a copy's fixed function argument (`specBodyOf`)
  if let .letE nm t v b _ := cur.consumeMData then
    if (← getThe State).specs.contains n then
      return ← withLocalDeclD nm t fun x => do
        modify fun s => { s with inlineLams := s.inlineLams.insert x.fvarId! v }
        walkFnParams n src exported hasInst noLoop plain unnamed xtps key (b.instantiate1 x) i tps vps
  match cur.consumeMData with
  | .lam nm domTy body _ =>
    if let some (some tExpr) := key[i]? then
      walkFnParams n src exported hasInst noLoop plain unnamed xtps key (body.instantiate1 tExpr) (i + 1) tps vps
    else
      withLocalDeclD nm domTy fun x => do
        let ld ← x.fvarId!.getDecl
        if ← isProp ld.type then
          walkFnParams n src exported hasInst noLoop plain unnamed xtps key (body.instantiate1 x) (i + 1) tps vps
        else if (← whnfR ld.type).isSort then
          let tnm ← fresh ld.userName
          modify fun s => { s with tyVars := s.tyVars.insert x.fvarId! tnm }
          walkFnParams n src exported hasInst noLoop plain unnamed xtps key (body.instantiate1 x) (i + 1) (tps ++ [tnm]) vps
        else if ← isErasedType ld.type then
          walkFnParams n src exported hasInst noLoop plain unnamed xtps key (body.instantiate1 x) (i + 1) tps vps
        else
          let irT ← ty ld.type
          let pBinder ← paramBinder ld.userName irT (unnamed[i]?.getD false)
          let vnm ← bindVar x.fvarId! pBinder irT
          walkFnParams n src exported hasInst noLoop plain unnamed xtps key (body.instantiate1 x) (i + 1) tps (vps ++ [(vnm, irT)])
  | body =>
    checkTableKeys body
    let ret ← tyOfExpr body
    let irBody ← withReader (fun c => { c with selfParams := vps.map (·.1), noLoop }) (lowerTo body .ret)
    let st ← get
    -- self tail calls as a loop (Leanto/TailLoop.lean), before the
    -- simplifications below (which would fold `if c then return f(…) else
    -- return false` into `return c && f(…)`); list parameters are then
    -- walked by index (`cursorize`). Not where a lambda captures a parameter
    -- (in most hosts it would see the loop's later values), nor in the plain
    -- copy `dump-ir --plain` prints.
    let captured := Leanto.IR.lambdaRefsBlock false {} irBody
    let (irBody, looped) := if plain || vps.any (captured.contains ·.1) then (irBody, false) else
      match Leanto.IR.tailLoopBody.tailLoopInner n (vps.map (·.1)) irBody with
      | some b => (b, true)
      | none => (irBody, false)
    let irBody := cseFieldLets (reuseListCons irBody)
    let irBody := Leanto.IR.inlineTemps st.temps (Leanto.IR.simpBool (Leanto.IR.inlineTemps st.temps irBody))
    let rec simpKnownMatch (b : List Stmt) : List Stmt :=
      let pickOpt (optV : Leanto.IR.Expr) (innerTy : Ty) (arms : List Arm) (d : Option (List Stmt)) : Option (List Stmt) :=
        match optV with
        | .prim .option_some [v] | .prim .option_some_boxed [v] =>
          match arms.find? (fun | .mk "some" _ _ => true | _ => false) with
          | some (.mk _ bs ab) =>
            match bs.lookup "val" with
            | some bn => some (.let_ bn innerTy v :: simpKnownMatch ab)
            | none => some (simpKnownMatch ab)
          | none => d.map simpKnownMatch
        | .prim .option_none [] =>
          match arms.find? (fun | .mk "none" _ _ => true | _ => false) with
          | some (.mk _ _ ab) => some (simpKnownMatch ab)
          | none => d.map simpKnownMatch
        | _ => none
      match b with
      | [] => []
      | .let_ n t (.prim .prod_mk [a, b']) :: .match_ (.prim .prod_fst [.var n']) (.option innerTy) arms d :: rest =>
        if n' == n then
          match pickOpt a innerTy arms d with
          | some chosen =>
            let tail := chosen ++ simpKnownMatch rest
            if (Leanto.IR.countBlock none {} tail).contains n then .let_ n t (.prim .prod_mk [a, b']) :: tail else tail
          | none => .let_ n t (.prim .prod_mk [a, b']) ::
              .match_ (.prim .prod_fst [.var n']) (.option innerTy)
                (arms.map fun | .mk c bs ab => .mk c bs (simpKnownMatch ab)) (d.map simpKnownMatch) ::
              simpKnownMatch rest
        else
          .let_ n t (.prim .prod_mk [a, b']) ::
            simpKnownMatch (.match_ (.prim .prod_fst [.var n']) (.option innerTy) arms d :: rest)
      | .let_ n t optV :: .match_ (.var n') (.option innerTy) arms d :: rest =>
        if n' == n then
          match pickOpt optV innerTy arms d with
          | some chosen =>
            let tail := chosen ++ simpKnownMatch rest
            if (Leanto.IR.countBlock none {} tail).contains n then .let_ n t optV :: tail else tail
          | none => .let_ n t optV ::
              .match_ (.var n') (.option innerTy)
                (arms.map fun | .mk c bs ab => .mk c bs (simpKnownMatch ab)) (d.map simpKnownMatch) ::
              simpKnownMatch rest
        else
          .let_ n t optV :: simpKnownMatch (.match_ (.var n') (.option innerTy) arms d :: rest)
      | .if_ c t e :: rest => .if_ c (simpKnownMatch t) (simpKnownMatch e) :: simpKnownMatch rest
      | .match_ sc ty arms d :: rest =>
        .match_ sc ty (arms.map fun | .mk c bs ab => .mk c bs (simpKnownMatch ab)) (d.map simpKnownMatch) ::
          simpKnownMatch rest
      | .loop lb :: rest => .loop (simpKnownMatch lb) :: simpKnownMatch rest
      | st :: rest => st :: simpKnownMatch rest
    let irBody := Leanto.IR.dropDead (simpKnownMatch (Leanto.IR.dropDead (Leanto.IR.mapExprs Leanto.IR.dropUnitStoresE irBody)))
    let irBody := if looped then Leanto.IR.cursorize vps st.used [.loop irBody] else irBody
    let doc ← Lean.findDocString? (← getEnv) src
    let requires ← if exported && !hasInst then erasedRequirements src else pure []
    let curried ← if exported && !hasInst then curriedArity src else pure 0
    let f : FnDecl := {
      name := n, typeParams := tps ++ xtps, params := vps, ret, body := irBody,
      source := ← sourceLoc? src, exported, doc, requires,
      curried := min curried vps.length
    }
    let rec collectStmtTys (acc : Std.HashMap String Ty) (b : List Stmt) : Std.HashMap String Ty :=
      b.foldl (init := acc) fun acc st => match st with
        | .let_ nm t _ | .var_ nm t _ | .declare nm t => acc.insert nm t
        | .if_ _ t e => collectStmtTys (collectStmtTys acc t) e
        | .match_ _ _ arms d =>
          let acc := arms.foldl (fun a (.mk _ _ ab) => collectStmtTys a ab) acc
          match d with | some db => collectStmtTys acc db | none => acc
        | .loop lb => collectStmtTys acc lb
        | _ => acc
    let tys := st.names.fold (init := ({} : Std.HashMap String Ty)) fun m id v =>
      match st.tys[id]? with | some t => m.insert v t | none => m
    let tys := collectStmtTys tys irBody
    return (f, tys)

/-- Lower one function `n` (or a `_boxed` monomorphized instance of `src`) into a `FnDecl`. -/
def lowerFn (n : Name) (exported : Bool) : M FnDecl := do
  let inst := (← get).insts.find? n
  -- (trial, docs/spikes/minimal-core) a copy of a library function at one
  -- function argument: its definition is the closed term `lowerSpecCall` made
  let spec := (← get).specs.find? n
  let src := match inst, spec with
    | some (b, _), _ => b
    | none, some (b, _) => b
    | none, none => n
  checkTrust src
  let env ← getEnv
  -- Reject `partial`, `opaque`, `unsafe` explicitly
  match env.find? src with
  | some (.opaqueInfo _) =>
    throwError "`partial` (and `opaque`) definitions (`{src}`) are not supported: Lean proves nothing about them, so no spec can hold of them"
  | some (.defnInfo dv) =>
    if dv.safety == .unsafe then
      throwError "`unsafe` definitions (`{src}`) are not supported: Lean does not check them, and proofs cannot see into them. Write it as an ordinary (safe) definition"
  | _ => pure ()
  let ci ← getConstInfo src
  let concreteLvls := if inst.isSome then some (concreteLevelsFor ci) else none
  let rawFnExpr ← if let some (_, body) := spec then pure body else match ← getUnfoldEqnFor? src with
    | some eqName =>
      let eqCi ← getConstInfo eqName
      let eqTy := match concreteLvls with
        | some lvls =>
          if eqCi.levelParams.length == lvls.length then eqCi.type.instantiateLevelParams eqCi.levelParams lvls
          else eqCi.type.instantiateLevelParams eqCi.levelParams (eqCi.levelParams.map fun _ => Level.zero)
        | none => eqCi.type
      forallTelescope eqTy fun xs eq => do
        match eq.eq? with
        | some (_, _, rhs) => mkLambdaFVars xs rhs
        | none => throwError "unfold equation `{eqName}` is not an equality"
    | none =>
      match ci.value? with
      | some v =>
        match concreteLvls with
        | some lvls => pure (v.instantiateLevelParams ci.levelParams lvls)
        | none => pure v
      | none => throwError "`{src}` is implemented natively (`@[extern]`); not supported"
  let targetArity ← if spec.isSome then lambdaTelescope rawFnExpr fun xs _ => pure xs.size
    else forallTelescopeReducing ci.type fun xs _ => pure xs.size
  let fnExpr ← etaExpandFnExpr targetArity rawFnExpr
  let unnamed ← if inst.isNone && spec.isNone then unnamedParams src else pure #[]
  let go (noLoop := false) (plain := false) : FnM (FnDecl × Std.HashMap String Ty) := do
    let instVarNames := ((← getThe State).instVars.find? n).getD #[]
    let rec withExtraTyVars (idx : Nat) (extra : Array Expr) (xtps : List String) :
        FnM (FnDecl × Std.HashMap String Ty) := do
      if h : idx < instVarNames.size then
        let nm := instVarNames[idx]
        withLocalDeclD nm (mkSort Level.one) fun x => do
          let xNm ← fresh nm
          modify fun s => { s with tyVars := s.tyVars.insert x.fvarId! xNm }
          withExtraTyVars (idx + 1) (extra.push x) (xtps ++ [xNm])
      else
        let key := ((inst.map (·.2)).getD #[]).map (·.map (·.instantiateRev extra))
        walkFnParams n src exported inst.isSome noLoop plain unnamed xtps key fnExpr 0 [] []
    withExtraTyVars 0 #[] []
  let saved ← get
  let (f, tys) ←
    try (go (noLoop := false)).run { self := n, selfParams := [] } |>.run' {}
    catch e =>
      let lib := (src.getRoot == `Array || src.getRoot == `List) && !isUserModule env src
      if lib && fnExpr.getUsedConstants.contains ``Id.instMonad then
        set saved
        let fn := src.componentsRev.headD .anonymous
        throwError "`{src}` is not supported yet: Lean's library writes it over a monad (`Id`), which leanto does not translate. Use the `List` version, which costs nothing (a `List` and an `Array` are the same value in generated code): `xs.toList.{fn} …` (and `.toArray` on an array result), or write it with `foldl`, `any`/`all`, `findIdx?`, `find?` or a `for` loop (docs/limitations.md)"
      throw e
  let plain ← if Leanto.IR.hasLoop f.body then
      (go (noLoop := true) (plain := true)).run { self := n, selfParams := [], noLoop := true } |>.run' {}
    else pure (f, tys)
  modify fun s => { s with plain := s.plain.insert n (plain.1.body, plain.2) }
  return f

end Leanto.Lower
