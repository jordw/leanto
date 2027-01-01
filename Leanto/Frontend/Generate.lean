import Leanto.Frontend.Progress
import Leanto.Frontend.Encode
import Leanto.Frontend.Functions
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-! From a Lean function to the core: `gen` writes the code of a term, `fnFor` that of a function, and `translateAll` a program. -/
namespace Leanto.Frontend
open Leanto.Core
open Lean Meta Elab Command

/-- `f ts`, the parts that are statements named first. -/
partial def place (names : List Name) (ts : List E) (f : List E → E) : M E := do
  let mut lets := []
  let mut out := []
  for t in ts, i in [0:ts.length] do
    if big (← get).forms t then
      let x ← fresh ((names[i]?).getD `v)
      lets := lets ++ [(x, t)]; out := out ++ [.var x]
    else out := out ++ [t]
  return lets.foldr (fun (x, t) b => .let_ x t b) (f out)

mutual
partial def gen (ρ : Ctx) (e : Expr) : M E := do
  let e := ← zeta (norm (← instantiateMVars e))
  if let some (_, x) := ρ.find? (·.1 == e) then return .var x
  regTy (← inferType e)
  if let some (e', _) ← toSparse? e then return ← gen ρ e'
  match ← view e with
  | .nat n => return .lit (.nat n)
  | .str s => return .lit (.str s)
  | .int n => return .lit (.int n)
  | .let_ n ty v b =>
    let v' ← gen ρ v
    let x ← fresh n
    withLocalDeclD n ty fun y => return .let_ x v' (← gen ((y, x) :: ρ) (b.instantiate1 y))
  | .ctor i fs =>
    for f in fs do
      let ft ← whnf (← inferType f)
      if ft.isForall && !(← isProp ft) then
        throwError "a function is stored in a value here{indentExpr e}\na function passed in as a parameter may only be called on its arguments, not stored in a value"
    let names ← match (← whnf (← inferType e)).getAppFn.constName?.bind (← getEnv).find? with
      | some (.inductInfo iv) => do dataOf iv.ctors[i]! (← argNames iv.ctors[i]! (← dataFields iv.ctors[i]!).size)
      | _ => pure []
    place names (← fs.mapM (gen ρ)) (.con (← label (← inferType e)) i)
  | .prim op as _ => place [] (← as.mapM (gen ρ)) (.prim op)
  | .ite c inst x y => return .case "Bool" (← genCond ρ c inst) [([], ← gen ρ y), ([], ← gen ρ x)]
  | .dite c inst x y =>
    let under (p f : Expr) : M E := withLocalDeclD `h p fun h => gen ρ (f.beta #[h])
    return .case "Bool" (← genCond ρ c inst) [([], ← under (mkNot c) y), ([], ← under c x)]
  | .cases app m ctors alts =>
    let s ← gen ρ app.getAppArgs[m]!
    let arms ← (ctors.zip alts).mapM fun (c, alt) => do
      let some (.ctorInfo cv) := (← getEnv).find? c | unreachable!
      forallBoundedTelescope (← inferType alt) cv.numFields fun ys _ => do
        let ds ← dataOf c ys.toList
        let xs ← ds.mapM fun y => do fresh (← y.fvarId!.getUserName)
        return (xs, ← gen (ds.zip xs ++ ρ) (alt.beta ys))
    return .case (← label (← inferType app.getAppArgs[m]!)) s arms
  | .proj x cn i =>
    let i := ((← dataFields cn).toList.take i).count true
    let l ← label (← inferType x)
    place [] [← gen ρ x] fun ts => .field l i ts.head!
  | .host f args =>
    let some (_, x) := ρ.find? (·.1 == f) | throwError "the function passed in as a parameter `{f}` is used where it isn't a parameter of the function:{indentExpr e}"
    place [] (← args.toList.mapM (gen ρ)) fun ts => .host (.var x) ts
  | .call f args =>
    let (st, caps, dyn) ← split args
    let env ← getEnv
    -- (a function that it is given can be the user's: what is wrong may be in that)
    let whole := ofLean env f && !(← givenFunction (st.filterMap id))
    let g ← if whole then (try fnFor f st caps dyn catch e => throw (inLibrary f e)) else fnFor f st caps dyn
    let ts := (← caps.toList.mapM (gen ρ)) ++ (← dyn.toList.mapM (gen ρ))
    let names := (((← get).fns.find? (·.name == g)).map (·.params.map Name.mkSimple)).getD []
    place names ts (.call g)

/-- A condition, as the Bool it decides. -/
partial def genCond (ρ : Ctx) (c inst : Expr) : M E := do
  if let some (_, b, t) := c.eq? then if t.isConstOf ``Bool.true then return ← gen ρ b
  gen ρ (mkApp2 (mkConst ``Decidable.decide) c inst)

/-- The core function of `f` at static arguments `st`, translating it if it is new. -/
partial def fnFor (f : Name) (st : Array (Option Expr)) (caps dyn : Array Expr) : M String := do
  checkPublic f
  for p in (← get).stack do
    if f == p.f then
      if ← sameStatic st p.static then
        modify fun s => { s with recs := s.recs.insert p.name.toName }
        return p.name
  checkFinite f st
  checkKnown f st
  let eqn ← equationOf f
  -- abstract the captures and the dynamic arguments
  let tys ← dyn.mapM fun a => do instantiateMVars (← inferType a)
  let fnTy ← inferType (← mkConstWithFreshMVarLevels f)
  let names ← forallTelescope fnTy fun xs _ => xs.mapM (·.fvarId!.getUserName)
  let dynNames := (Array.range st.size).filter (fun i => st[i]!.isNone) |>.map fun i => names[i]!
  let isPlain := caps.isEmpty && st.all Option.isNone
  let closed := caps.isEmpty && st.all fun a => a.all fun a => !a.hasFVar && !a.hasMVar
  if closed then
    for c in (← get).shared do
      -- no definitions unfolded: that two long functions differ can take forever to find out, and a miss costs one more helper
      if f == c.f then if ← withReducibleAndInstances (sameStatic st c.static) then return c.name
  let g ← nameCopy f st closed
  smallLog s!"translating {g}"
  if closed then modify fun s => { s with shared := { f, static := st, name := g } :: s.shared }
  if isPlain then modify fun s => { s with plain := s.plain.insert f g }
  let outerVars := (← get).vars
  modify fun s => { s with vars := {} }
  withLocalDeclsDND (dynNames.zip tys) fun ys => do
    let all := fill st ys
    let app ← mkAppOptM f (all.map some)
    let args := caps ++ ys
    let body ← bodyOf f eqn app all caps ys
    let capNames ← caps.mapM fun c => do fresh (← c.fvarId!.getUserName)
    let yNames ← dynNames.mapM fun n => fresh n
    let params := (capNames ++ yNames).toList
    let old := (← get).stack
    modify fun s => { s with stack := { f, static := st, name := g, captures := caps, dyn := ys } :: s.stack }
    checkHostCalls f body.rhs
    -- (an operation on an array of a type needs the type's encoding; what is wrong with a type is said where it is recorded)
    for y in args do ensureIfAny (← inferType y)
    let code ← withCurrHeartbeats do gen (args.toList.zip params) (norm body.rhs)
    modify fun s => { s with stack := old }
    for y in args do regTy (← inferType y)
    regTy (← inferType app)
    let sig := (← args.toList.mapM fun x => do tyOf (← inferType x), ← tyOf (← inferType app))
    let fn : Fn := {
      name := g, lean := ← mkLambdaFVars args app, eqn := ← body.loop.getDM (mkLambdaFVars args body.thm)
      params, sig, code, recursive := (← get).recs.contains g.toName }
    checkTail f fn app args body.rhs
    modify fun s => { s with fns := s.fns.push fn, vars := outerVars }
  return g
end

/-- `fs` and what they call, translated; callees first. `words`: what no variable is called. -/
def translateAll (fs : List Name) (forms : Bool := true) (words : List String := []) : MetaM St := do
  let go : M Unit := fs.forM fun f => do
    let t ← inferType (← mkConstWithFreshMVarLevels f)
    forallTelescope t fun xs out => do
      let indexed (t : Expr) : M Unit := do
        let some c := (← whnf t).getAppFn.constName? | return
        if let some (.inductInfo iv) := (← getEnv).find? c then if iv.numIndices > 0 && !(← isProp t) then throwError "a type with an index is not supported yet: {c}. A parameter, the same in every constructor, is"
      indexed out
      for x in xs do
        let p ← inferType x
        indexed p
        if ← isProp p then
          let p := (← ppExpr p).pretty (width := 100000)
          throwError "`{(← x.fvarId!.getUserName).eraseMacroScopes} : {p}` is a proof, and an exported function can't take one: code in another language has no proof to pass. Export a function without it that tests the condition (`if h : {p} then … else …`) and calls this one with `h`; this one then needs no `@[leanto]`"
      let (st, caps, dyn) ← split xs
      discard <| fnFor f st caps dyn
  let env ← getEnv
  let lower (t : String) : String := match t.toList with | c :: cs => String.ofList (c.toLower :: cs) | [] => t
  let outside := fs.foldl (fun s f => s.insert (own env lower f).toName) {}
  let done := (← go.run { forms, outside, roots := fs, words := .ofList (words.map (·.toName)) }).2
  return { toProgram := done.toProgram, used := done.used }

def translate (f : Name) : MetaM St := translateAll [f]

end Leanto.Frontend
