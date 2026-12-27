import Leanto.Frontend.Progress
import Leanto.Frontend.Encode
import Leanto.Frontend.Loops
import Leanto.Frontend.Copies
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
    let g ← fnFor f st caps dyn
    let ts := (← caps.toList.mapM (gen ρ)) ++ (← dyn.toList.mapM (gen ρ))
    let names := (((← get).fns.find? (·.name == g)).map (·.params.map Name.mkSimple)).getD []
    place names ts (.call g)

/-- A condition, as the Bool it decides. -/
partial def genCond (ρ : Ctx) (c inst : Expr) : M E := do
  if let some (_, b, t) := c.eq? then if t.isConstOf ``Bool.true then return ← gen ρ b
  gen ρ (mkApp2 (mkConst ``Decidable.decide) c inst)

/-- The core function of `f` at static arguments `st`, translating it if it is new. -/
partial def fnFor (f : Name) (st : Array (Option Expr)) (caps dyn : Array Expr) : M String := do
  -- across models, only public operations: a caller in one model reaching a
  -- non-public declaration of another is refused, by name and place. Within
  -- a model, and into shared helpers, anything goes.
  let caller := (← get).stack.head?.map (·.f)
  match caller, Leanto.declModel (← getEnv) f with
  | some c, some cm =>
    match Leanto.declModel (← getEnv) c with
    | some km =>
      if km != cm && !Leanto.isPublic (← getEnv) f && !(← modelMachinery (← getEnv) f) then
        throwError "{c} calls {f}, which is not part of {cm}'s public API ({Leanto.modelWhy c cm})"
    | none => pure ()
  | _, _ => pure ()
  for p in (← get).stack do
    if f == p.f then
      if ← sameStatic st p.static then
        modify fun s => { s with recs := s.recs.insert p.name.toName }
        return p.name
  -- Recursion that changes a function argument would specialise `f` afresh at
  -- every call (`shift (fun x => f x + 1) n`, then again on that lambda, …):
  -- no finite set of copies, so refuse here instead of translating forever.
  -- A different copy nested inside this one is fine when it does not lead back
  -- (`applyTwice (fun y => applyTwice inc y) x`), copies calling each other are
  -- fine, and a helper may be specialised afresh inside another function's
  -- body at several depths (`mapAllGo` in a parser). What grows without bound
  -- is a function argument built out of the ancestor copy's own world: it
  -- contains that copy's function argument, or one of its capture/dynamic
  -- parameters (which the next copy would capture afresh, renamed). One that is
  -- smaller than each before it can't go on without end: a loop in a loop is
  -- written inside of the function that the outer loop has. And one that grows once can come back to where it was (lists in lists
  -- of a type: `map`, in it a `map` of a `map`, and in that the first one), so it takes a few copies in a row to say so.
  let ancestors := (← get).stack.filter (·.f == f)
  unless ancestors.isEmpty do
    for i in [0:st.size] do
      match st[i]? with
      | some (some x) =>
        if ← funTy x then
          let ys ← ancestors.filterMapM fun p => pure ((p.static[i]?).bind fun o => o)
          let params := ancestors.flatMap fun p => p.captures.toList ++ p.dyn.toList
          let xN := norm x
          if ys.length ≥ 4 && !(ys.all fun y => xN.sizeWithoutSharing < (norm y).sizeWithoutSharing) && (← ys.allM fun y => do return !(← isDefEq x y)) &&
              (params.any (containsSub · xN) || ys.any fun y => xN != norm y && containsSub (norm y) xN) then
            throwError "{f} is called recursively with a different function argument: the function changes between calls, so there is no finite specialisation (specialising it would need a fresh copy at every call). Keep the same function at recursive calls, or pass what changes as an ordinary argument"
      | _ => pure ()
  -- A function argument must be known at every call reachable from an exported
  -- function: a definition, a lambda, or a partial application of a definition
  -- to translated arguments. Anything else (a parameter, a choice between
  -- functions) has no first-order copy.
  for a in st do
    match a with
    | some a =>
      if (← funTy a) && !(← knownFun? a) then
        let h := (norm a).getAppFn
        if h.isFVar then
          let nm ← h.fvarId!.getUserName
          throwError "`{nm}` is a function passed in as a parameter: leanto calls only definitions. Here it is passed to `{f}`, which leanto cannot specialise to it: a callback may be called, or passed on unchanged to a definition that only calls it"
        throwError "{f} is called with a function that is not a definition, a lambda, or a partial application of a definition, so leanto cannot specialise it:{indentExpr a}\nPass a known function instead"
    | none => pure ()
  if let some (t, use) := stdOnly.find? fun (t, _) => t.isPrefixOf f then
    throwError "{t} isn't supported: use {use}, which every language has and whose order is the keys'"
  let eqn ← match ← loopOf? f with
    | some thm => pure thm
    | none => match ← unfolding? f with
      | some thm => pure thm
      | none =>
        if (← getConstInfo f) matches .opaqueInfo _ then
          throwError "`{f}` has no equation in Lean, since it is `partial`{if f.toString.endsWith ".beq" then ", as what `deriving BEq` makes for a type that is inside of a list or an option of itself is: write the comparison as a function (`def same : T → T → Bool`)" else ": show that it ends (`termination_by`)"}"
        throwError "no unfolding theorem for {f}"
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
  -- a library function without a function argument is shared, so it isn't named after its first user
  let noFun ← st.allM fun a => do match a with
    | some a => return !(← whnf (← inferType a)).isForall
    | none => return true
  let outer := (← get).stack.map (·.name)
  -- Library copies keep the names they have always had (README shows
  -- `subtotal_foldl` verbatim); only a user's own helper is named for the
  -- known function it was specialised to.
  let libraryFn := ["Init.", "Std.", "Leanto.", "List.", "Array.", "String.", "Nat.", "Int.",
    "Char.", "Bool.", "Option.", "Except."].any (fun p => f.toString.startsWith p)
  let funHints ← if libraryFn then pure [] else st.toList.filterMapM fun a => do
    match a with
    | some a => if ← funTy a then return some ("_".intercalate (List.take 3 (funParts a).eraseDups)) else return none
    | none => return none
  let g ← freshFn f (if closed && noFun then [] else outer) ("_".intercalate funHints)
  smallLog s!"translating {g}"
  if closed then modify fun s => { s with shared := { f, static := st, name := g } :: s.shared }
  if isPlain then modify fun s => { s with plain := s.plain.insert f g }
  let outerVars := (← get).vars
  modify fun s => { s with vars := {} }
  withLocalDeclsDND (dynNames.zip tys) fun ys => do
    let all := fill st ys
    let app ← mkAppOptM f (all.map some)
    -- the equation may be about the function before its last arguments
    let k ← forallTelescope (← inferType (← mkConstWithFreshMVarLevels eqn)) fun zs _ => return min zs.size all.size
    let mut thm ← mkAppOptM eqn ((all.extract 0 k).map some)
    for a in all.extract k all.size do thm ← mkCongrFun thm a
    let some (_, _, rhs) := (← instantiateMVars (← inferType thm)).eq? | throwError "unfolding theorem of {f}"
    let mut rhs := rhs
    let mut eqnOverride : Option Expr := none
    let tried ← try tryFoldr f eqn all caps ys (← inferType app) rhs catch _ => pure none
    match tried with
    | some (r', e') => rhs := r'; eqnOverride := some e'
    | none =>
      let written := rhs
      if let some start ← consLoop? f eqn then
        let first ← (all.extract k all.size).foldlM (fun t a => mkCongrFun t a) (← mkAppOptM start ((all.extract 0 k).map some))
        if let some (_, _, r) := (← instantiateMVars (← inferType first)).eq? then
          rhs := r; eqnOverride := some (← mkLambdaFVars (caps ++ ys) first)
          checkRepeatedHost f (norm written)
    if [``Loop.loop, ``Loop.range, ``Loop.steps].contains f then
      if let some (r', e') ← loopEnds? (caps ++ ys) (← inferType app) rhs thm then rhs := r'; eqnOverride := some e'
    let capNames ← caps.mapM fun c => do fresh (← c.fvarId!.getUserName)
    let yNames ← dynNames.mapM fun n => fresh n
    let old := (← get).stack
    modify fun s => { s with stack := { f, static := st, name := g, captures := caps, dyn := ys } :: s.stack }
    match f with
    | .str of "small_onto" =>
      try checkRepeatedHost f (norm rhs) catch _ =>
        throwError "{of} makes a list by calling itself for the rest of it, which leanto turns into a loop, and it can't check the calls of a function passed in once it is one. Use `map`, `filterMap` or `filter` on the list, or pass what is made so far as an argument (`go (x :: rest) made = go rest (f x :: made)`) and `reverse` it at the end"
    | _ => checkRepeatedHost f (norm rhs)
    -- (an operation on an array of a type needs the type's encoding; what is wrong with a type is said where it is recorded)
    for y in caps ++ ys do ensureIfAny (← inferType y)
    let code ← withCurrHeartbeats do gen ((caps ++ ys).toList.zip (capNames ++ yNames).toList) (norm rhs)
    modify fun s => { s with stack := old }
    for y in caps ++ ys do regTy (← inferType y)
    regTy (← inferType app)
    let sig := (← (caps ++ ys).toList.mapM fun x => do tyOf (← inferType x), ← tyOf (← inferType app))
    -- Recursion over a list/array that is not a tail call grows the
    -- host stack per element (overflows around 100k in generated code).
    -- Tail-recursive shapes already become loops in every printer;
    -- refuse the rest here, by name, instead of crashing at runtime.
    -- (Recursion over a user's own inductive is left alone, whatever else
    -- the function takes: its depth is the value's depth, not a list
    -- length, and gen names the argument, Deep.lean.)
    -- library/test code is exempt (its recursion is trusted and
    -- bounded by construction); user modules are checked
    let libraryModule := ["Init.", "Std.", "Leanto.Map", "Leanto.Set", "Leanto.Key", "Leanto.Core.Loop",
      "Leanto.Core.AsOp", "Small.Test",
      "List.", "Array.", "String.", "Nat.", "Int.", "Char.", "Bool.", "Option.", "Except."].any (fun p => f.toString.startsWith p)
    if nonTailCall g code true && !libraryModule && sig.1.any (fun t => match t with | .arr _ => true | .data l => l.startsWith "List<" | _ => false) &&
        !(← (← deepIn f app (caps ++ ys) g (capNames ++ yNames).toList code).anyM fun i => do ownRecursive (← inferType (caps ++ ys)[i]!)) then
      throwError "{f}: recursive call not in tail position (grows the stack per element; generated code would overflow around 100,000 elements{if hasHostCall rhs then "; and a loop from the last element would call a function passed in as a parameter in another order than Lean's" else ""}): rewrite as a fold (`List.foldl (·+·) 0 xs`, `Array.foldl`), or make the recursion tail-recursive with an accumulator" 
    let eqnFinal ← match eqnOverride with
      | some e => pure e
      | none => mkLambdaFVars (caps ++ ys) thm
    let fn : Fn := {
      name := g, lean := ← mkLambdaFVars (caps ++ ys) app, eqn := eqnFinal
      params := (capNames ++ yNames).toList, sig, code, recursive := (← get).recs.contains g.toName }
    modify fun s => { s with fns := s.fns.push fn, vars := outerVars }
  return g
end

/-- `fs` and what they call, translated; callees first. -/
def translateAll (fs : List Name) (forms : Bool := true) : MetaM St := do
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
  return { toProgram := (← go.run { forms, outside, roots := fs }).2.toProgram }

def translate (f : Name) : MetaM St := translateAll [f]

end Leanto.Frontend
