import Leanto.Frontend.Progress
import Leanto.Frontend.Encode
import Leanto.Frontend.Copies
import Leanto.Core.Kernel
import Leanto.Core.Names
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-! The proof that a function's code evaluates to what the Lean function returns: `prove` walks the code and the term together, one rule for
each form, and `proveAll` has the kernel check a theorem for each function. -/
namespace Leanto.Frontend
open Leanto.Core
open Lean Meta Elab Command

structure PCtx where
  /-- the oracle: a variable, over which every theorem is stated -/
  o : Expr
  P : Expr
  fns : Array Fn
  /-- each function's theorem, or its induction hypotheses while it is being proved -/
  thms : Std.HashMap String (Expr ⊕ List Expr)
  /-- the parameters that hold a function the host passed in: the parameter, its number, and that the oracle
  agrees with it there -/
  cb : List (Expr × Expr × Expr) := []
  /-- that a call finds each function in the program, proved once for all its calls -/
  found : Std.HashMap String Expr := {}

def tBind : Expr := mkApp2 (mkConst ``Prod [0, 0]) tStr (mkConst ``V)
def envCons (x : String) (v ρ : Expr) : Expr :=
  mkApp3 (mkConst ``List.cons [0]) tBind (mkApp4 (mkConst ``Prod.mk [0, 0]) tStr (mkConst ``V) (mkStrLit x) v) ρ
def envNil : Expr := mkApp (mkConst ``List.nil [0]) tBind
def mkEnv (xs : List (String × Expr)) (ρ : Expr) : Expr := xs.foldr (fun (x, v) r => envCons x v r) ρ
def evT (c : PCtx) (ρ t v : Expr) : Expr := mkApp (mkApp4 (mkConst ``Ev) c.o c.P ρ t) v

/-- A variable of function type: a parameter that holds a function the host passed in. -/
def isCb (x : Expr) : MetaM Bool := do
  let t ← whnf (← inferType x)
  return t.isForall && !(← isProp t)

/-- How the core holds `e`: a parameter that holds a host function holds its number. -/
def encC (c : PCtx) (e : Expr) : MetaM Expr :=
  match c.cb.find? (·.1 == e) with
  | some (_, k, _) => return mkApp (mkConst ``V.nat) k
  | none => mkEnc e

/-- That the oracle's function `k` is `g`: on encoded arguments it returns the encoded value of `g`. -/
def hostAgree (c : PCtx) (g k : Expr) : MetaM Expr := do
  forallTelescope (← inferType g) fun as _ => do
    let vs ← as.toList.mapM mkEnc
    let call := mkApp3 (mkConst ``Oracle.ext) c.o k (mkL (mkConst ``V) vs)
    let some_ := mkApp2 (mkConst ``Option.some [0]) (mkConst ``V) (← mkEnc (mkAppN g as))
    mkForallFVars as (← mkEq call some_)

/-- The binders after a function's parameters: for each parameter that holds a host function, its number and that
the oracle agrees with it. -/
def withCbs {α} (c : PCtx) (xs : Array Expr) (go : PCtx → Array Expr → MetaM α) : MetaM α := do
  let gs ← xs.filterM isCb
  let rec loop (i : Nat) (extra : Array Expr) (cb : List (Expr × Expr × Expr)) : MetaM α := do
    if h : i < gs.size then
      withLocalDeclD `k (mkConst ``Nat) fun k => do
        let c' := { c with cb }
        withLocalDeclD `hk (← hostAgree c' gs[i] k) fun hk =>
          loop (i + 1) (extra.push k |>.push hk) (cb ++ [(gs[i], k, hk)])
    else go { c with cb } extra
  loop 0 #[] []

/-- `withCbs` when the binders are there already (in `extra`, as `withCbs` gives them). -/
def cbsOf (c : PCtx) (xs extra : Array Expr) : MetaM PCtx := do
  let gs ← xs.filterM isCb
  let mut cb := []
  for g in gs, i in [0:gs.size] do
    cb := cb ++ [(g, extra[2 * i]!, extra[2 * i + 1]!)]
  return { c with cb }

/-- `p : Ev P ρ t (enc e)` as one of the constructor's parts, or (`back`) the other way. -/
def inParts (c : PCtx) (ρ t : Expr) (h? : Option Expr) (p : Expr) (back : Bool := false) : MetaM Expr := do
  let some h := h? | return p
  let h ← if back then pure h else mkEqSymm h
  let some (V, a, b) := (← inferType h).eq? | return p
  transport V a b (← withLocalDeclD `z V fun z => mkLambdaFVars #[z] (evT c ρ t z)) h p

def rflOf (α a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) α a
/-- That the program has `f`. -/
def found (c : PCtx) (f : String) : MetaM Expr := do
  let some h := c.found[f]? | throwError "no theorem that finds {f}"
  return h
def natRfl (n : Nat) : Expr := rflOf (mkConst ``Nat) (mkRawNatLit n)

/-- `Ev.case`, taken at constructor `t` with field values `vs`. -/
def mkCase (c : PCtx) (ty : String) (ρ s : Expr) (t : Nat) (vs : List Expr) (arms : List (List String × E)) (v hs hb : Expr) : Expr :=
  let (xs, b) := arms[t]!
  mkAppN (mkConst ``Ev.case) #[c.o, c.P, ρ, mkStrLit ty, s, mkRawNatLit t, mkL (mkConst ``V) vs,
    mkL tArm (arms.map fun (xs, b) => qArm xs (qE b)), qNames xs, qE b, v, hs,
    rflOf (mkApp (mkConst ``Option [0]) tArm) (mkApp2 (mkConst ``Option.some [0]) tArm (qArm xs (qE b))),
    natRfl xs.length, hb]

/-- In `t`, the list of an array that is a field of a record, and the record: `x.kids.toList`, and `x`. -/
def arrayField? (env : Environment) (t : Expr) : Option (Expr × Expr) := do
  let e ← t.find? fun e => !e.hasLooseBVars && e.isAppOfArity ``Array.toList 2 &&
    match e.appArg!.getAppFn with
    | .const p _ => (env.getProjectionFnInfo? p).any fun i => e.appArg!.getAppNumArgs == i.numParams + 1
    | _ => false
  let x := e.appArg!.appArg!
  guard x.isFVar
  return (e, x)

/-- That a recursive call's argument is smaller, as Lean shows it for the definition itself. -/
partial def smaller (t : Expr) : MetaM Expr := do
  let s ← saveState
  try asItIs catch err =>
  s.restore
  -- the list of an array that is a field of a record is smaller than the record (a `for` walks that list)
  if let some (e, x) := arrayField? (← getEnv) t then
    let y ← withLocalDeclD `y (← inferType x) fun y => do
      let part := e.replace fun s => if s == x then some y else none
      let goal ← mkForallFVars #[y] (← mkAppM ``LT.lt #[← mkAppM ``sizeOf #[part], ← mkAppM ``sizeOf #[y]])
      let log ← Core.getMessageLog
      Term.TermElabM.run' do
        let pf ← Term.elabTermEnsuringType (← `(by intro y; cases y; simp [Smaller.toList] <;> omega)) goal
        Term.synthesizeSyntheticMVarsNoPostponing
        let pf ← instantiateMVars pf
        Core.setMessageLog log
        if pf.hasSorry then throwError "not shown smaller:{indentExpr t}"
        return pf
    let h := mkApp y x
    let on (a b : Expr) := b.replace fun s => if s == e then some a else none
    let pf ← withLocalDeclD `part (← inferType e) fun z => do
      withLocalDeclD `lt (on z (← instantiateMVars (← inferType h))) fun lt => do mkLambdaFVars #[z, lt] (← smaller (on z t))
    return mkApp2 pf e h
  -- what is left of a list is no larger, whatever it is (how much smaller it is, as a merge sort needs, this forgets: so it comes second)
  if let some e := t.find? fun e => !e.hasLooseBVars && (Smaller.parts.any fun (f, _) => e.isAppOf f) then
    let some (_, thm) := Smaller.parts.find? fun (f, _) => e.isAppOf f | unreachable!
    let h ← mkAppM thm (e.getAppArgs.extract 1 e.getAppNumArgs)
    let on (x y : Expr) := y.replace fun s => if s == e then some x else none
    let pf ← withLocalDeclD `part (← inferType e) fun x => do
      withLocalDeclD `le (on x (← instantiateMVars (← inferType h))) fun le => do mkLambdaFVars #[x, le] (← smaller (on x t))
    return mkApp2 pf e h
  throw err
where asItIs : MetaM Expr := do
  let log ← Core.getMessageLog
  Term.TermElabM.run' do
    let pf ← Term.elabTermEnsuringType (← `(by first | decreasing_tactic | (simp at *; omega) | omega | exact Nat.mod_lt _ (by first | omega | (simp at *; omega)) | (simp [Smaller.reverse, Smaller.toList, Smaller.toArray] at * <;> omega) | (simp_all [Smaller.toList, Smaller.pair] <;> omega) | (subst_vars; simp; done) | (subst_vars; simp; omega) | (simp_all; done) | (simp_all; omega))) t
    Term.synthesizeSyntheticMVarsNoPostponing
    let pf ← instantiateMVars pf
    Core.setMessageLog log
    if pf.hasSorry then throwError "not shown smaller:{indentExpr t}"
    return pf

partial def dbgE : E → String
  | .var x => x | .lit _ => "lit" | .let_ x a b => s!"(let {x} := {dbgE a}; {dbgE b})"
  | .con t i es => s!"(con {t}.{i} {es.map dbgE})" | .field _ i e => s!"(field {i} {dbgE e})"
  | .call f es => s!"(call {f} {es.map dbgE})" | .prim o es => s!"(prim {opName o} {es.map dbgE})"
  | .case _ s arms => s!"(case {dbgE s} {arms.map fun a => dbgE a.2})" | .host f es => s!"(host {dbgE f} {es.map dbgE})"

/-- The arguments of `fn` (captures, then the rest) at which it is the call `e`. -/
partial def callArgs (fn : Fn) (e : Expr) (caps dyn : Array Expr) : MetaM (List Expr) := do
  let (ms, _, b) ← lambdaMetaTelescope fn.lean
  let known : MetaM Bool := do
    -- (`g x x` doesn't say what `g` is, nor does `g p.1`)
    if caps.size + dyn.size != ms.size then return false
    for m in ms, x in caps do unless ← isDefEq m x do return false
    isDefEq b e
  unless (← isDefEq b e) || (← known) do throwError "the call{indentExpr e}\nis not{indentExpr b}"
  let xs ← ms.mapM instantiateMVars
  let k := xs.size - dyn.size
  return (xs.extract 0 k ++ dyn).toList

/-- Whether `t` is `want` where the functions `open_` in it are some of `hosts`: `g x x` doesn't say what `g` is, nor does `g p.1`. -/
partial def withHost (hosts : List Expr) (t want : Expr) : List Expr → MetaM Bool
  | [] => isDefEq t want
  | m :: ms => hosts.anyM fun x => checkpointDefEq do if ← isDefEq m x then withHost hosts t want ms else return false

/-- The body of `fn` at arguments `xs` evaluates to the call's value. -/
partial def proofOf (c : PCtx) (fn : Fn) (xs : List Expr) : MetaM Expr := do
  match c.thms[fn.name]? with
  | some (.inl thm) =>
    -- for each parameter that holds a host function: the caller's number for it, and that the oracle agrees with it
    let ps ← lambdaTelescope fn.lean fun ys _ => ys.mapM isCb
    let mut extra := #[]
    for x in xs, isc in ps.toList do
      if isc then
        let some (_, k, hk) := c.cb.find? (·.1 == x) | throwError "{fn.name} is called on a function that isn't a parameter of the caller:{indentExpr x}"
        extra := extra.push k |>.push hk
    return mkAppN thm (xs.toArray ++ extra)
  | some (.inr ihs) =>
    let want := evT c (mkEnv (fn.params.zip (← xs.mapM (encC c))) envNil) (qE fn.code) (← mkEnc (fn.lean.beta xs.toArray))
    for ih in ihs do
      let (ms, _, t) ← forallMetaTelescope (← inferType ih)
      let hosts ← xs.filterM fun x => return (← whnf (← inferType x)).isForall
      let open_ ← ms.toList.filterM fun m => do let t ← inferType m; return (← whnf t).isForall && !(← isProp t)
      if (← isDefEq t want) || (← withHost hosts t want open_) then
        for m in ms do
          let t ← instantiateMVars (← m.mvarId!.getType)
          if (← isProp t) && !(← m.mvarId!.isAssigned) then
            -- that the oracle agrees with a host function is what the caller has
            let mut got := false
            for (_, _, hk) in c.cb do
              if !got && (← isDefEq t (← inferType hk)) then m.mvarId!.assign hk; got := true
            unless got do m.mvarId!.assign (← smaller t)
        return ← instantiateMVars (mkAppN ih ms)
    throwError "no induction hypothesis for{indentExpr (fn.lean.beta xs.toArray)}"
  | none => throwError "{fn.name} is not proved yet"

mutual
/-- A proof of `Ev P ρ ⌜t⌝ (enc e)`. -/
partial def prove (c : PCtx) (ρ : Expr) (t : E) (e : Expr) : MetaM Expr := do
  let e := ← zeta (norm (← instantiateMVars e))
  let ve ← encC c e
  -- `e` through its equation `h : e = e'`
  let through (e' h : Expr) : MetaM Expr := do
    let p ← prove c ρ t e'
    let motive ← withLocalDeclD `z (← inferType e) fun z => do mkLambdaFVars #[z] (evT c ρ (qE t) (← mkEnc z))
    transport (← inferType e) e e' motive h p
  if (t matches .var _ | .lit _) && e.isApp then
    if let some (e', h) ← toSparse? e then return ← through e' h
  match t with
  | .var x => return mkAppN (mkConst ``Ev.var) #[c.o, c.P, ρ, mkStrLit x, ve,
      rflOf (mkApp (mkConst ``Option [0]) (mkConst ``V)) (mkApp2 (mkConst ``Option.some [0]) (mkConst ``V) ve)]
  | .lit v => return mkApp4 (mkConst ``Ev.lit) c.o c.P ρ (qV v)
  | _ =>
  if let some (e', h) ← toSparse? e then return ← through e' h
  let v ← view e
  if let .let_ x _ tb := t then unless v matches .let_ .. do
    -- a part that gen named first
    let rec inner : E → E | .let_ _ _ b => inner b | b => b
    let some i := (match inner tb with | .con _ _ ts | .prim _ ts | .call _ ts | .host _ ts => ts | .field _ _ s => [s] | _ => []).findIdx? (fun t => match t with | E.var y => y == x | _ => false)
      | throwError "no place for {x}"
    let as ← match v with
      | .ctor _ as | .prim _ as _ => pure as
      | .proj y _ _ => pure [y]
      | .call f args => do let (_, caps, dyn) ← split args; let _ := f; pure (caps ++ dyn).toList
      | .host _ args => pure args.toList
      | _ => throwError "no place for {x}"
    return ← prove c ρ t (← nameFirst e as[i]! (once := true))
  match t, v with
  | .let_ x tv tb, .let_ _ ty v b =>
    let hv ← prove c ρ tv v
    let hb ← withLocalDeclD `y ty fun y => do
      mkLambdaFVars #[y] (← prove c (envCons x (← mkEnc y) ρ) tb (b.instantiate1 y))
    return mkAppN (mkConst ``Ev.let_) #[c.o, c.P, ρ, mkStrLit x, qE tv, qE tb, ← mkEnc v, ve, hv, mkApp hb v]
  | .con ty i ts, .ctor _ fs =>
    let (hs, vs) ← proves c ρ ts fs
    let pf := mkAppN (mkConst ``Ev.con) #[c.o, c.P, ρ, mkStrLit ty, mkRawNatLit i, mkL (mkConst ``E) (ts.map qE), vs, hs]
    let k ← if (← isConstructorApp? e).isSome then pure e else pure ((← toCtor? e).getD e)
    inParts c ρ (qE t) (← conEq? k) pf (back := true)
  | .prim op ts, .prim _ xs ok =>
    let (hs, vs) ← proves c ρ ts xs
    return mkAppN (mkConst ``Ev.prim) #[c.o, c.P, ρ, qOp op, mkL (mkConst ``E) (ts.map qE), vs, ve, hs, ok]
  | .host ft ts, .host g args =>
    let some (_, k, hk) := c.cb.find? (·.1 == g) | throwError "the function passed in as a parameter `{g}` is used where it isn't a parameter of the function"
    let hf ← prove c ρ ft g
    let (hs, vs) ← proves c ρ ts args.toList
    return mkAppN (mkConst ``Ev.host) #[c.o, c.P, ρ, qE ft, mkL (mkConst ``E) (ts.map qE), k, vs, ve, hf, hs, mkAppN hk args]
  | .case _ s [(_, t0), (_, t1)], .ite p inst x y =>
    let hs ← proveCond c ρ s p inst
    let ty := noId (← inferType e)
    let i ← synthInstance (← mkAppM ``Enc #[ty])
    let under (q : Expr) (t : E) (x : Expr) : MetaM Expr :=
      withLocalDeclD `h q fun h => do mkLambdaFVars #[h] (← prove c ρ t x)
    return mkAppN (mkConst ``Ev.ite') #[c.o, c.P, ρ, qE s, qE t0, qE t1, ty, i, p, inst, x, y, hs,
      ← under p t1 x, ← under (mkNot p) t0 y]
  | .case _ s [(_, t0), (_, t1)], .dite p inst x y =>
    let hs ← proveCond c ρ s p inst
    let ty := noId (← inferType e)
    let i ← synthInstance (← mkAppM ``Enc #[ty])
    let under (q : Expr) (t : E) (f : Expr) : MetaM Expr :=
      withLocalDeclD `h q fun h => do mkLambdaFVars #[h] (← prove c ρ t (f.beta #[h]))
    return mkAppN (mkConst ``Ev.dite) #[c.o, c.P, ρ, qE s, qE t0, qE t1, ty, i, p, inst, x, y, hs,
      ← under p t1 x, ← under (mkNot p) t0 y]
  | .field ty j s, .proj x cn i =>
    let some (.ctorInfo cv) := (← getEnv).find? cn | unreachable!
    let .const ind _ := (← whnf (← inferType x)).getAppFn | unreachable!
    let vs ← (← dataOf cn (List.range cv.numFields)).mapM fun j => mkEnc (mkProj ind j x)
    let mut hs ← prove c ρ s x
    if ← isNested (← whnf (← inferType x)) then hs ← inParts c ρ (qE s) (some (mkApp (mkConst ((← encName (← whnf (← inferType x))) ++ `parts)) x)) hs
    return mkAppN (mkConst ``Ev.field) #[c.o, c.P, ρ, mkStrLit ty, mkRawNatLit j, qE s, mkRawNatLit 0, mkL (mkConst ``V) vs, ve, hs,
      rflOf (mkApp (mkConst ``Option [0]) (mkConst ``V)) (mkApp2 (mkConst ``Option.some [0]) (mkConst ``V) vs[j]!)]
  | .case ty s arms, .cases app m ctors alts =>
    let args := app.getAppArgs
    let x := args[m]!
    let hs ← prove c ρ s x
    -- a scrutinee that is a constructor (the case of an induction): its arm, at its fields
    if let .const k _ := x.getAppFn then
      if let some (.ctorInfo cv) := (← getEnv).find? k then
        let fs := x.getAppArgs.toList.drop cv.numParams
        let vs ← (← dataOf k fs).mapM mkEnc
        let (xs, b) := arms[cv.cidx]!
        let hb ← prove c (mkEnv (xs.zip vs) ρ) b (alts[cv.cidx]!.beta fs.toArray)
        return mkCase c ty ρ (qE s) cv.cidx vs arms ve (← inParts c ρ (qE s) (← conEq? x) hs) hb
    let .const k ls := app.getAppFn | unreachable!
    let some (.inductInfo iv) := (← getEnv).find? k.getPrefix | unreachable!
    let xT ← whnf (← inferType x)
    let motive ← withLocalDeclD `y xT fun y => do
      mkLambdaFVars #[y] (← mkArrow (← mkEq x y) (← mkArrow (evT c ρ (qE s) (← mkEnc y))
        (evT c ρ (qE t) (← mkEnc (mkAppN app.getAppFn (args.set! m y))))))
    let minors ← (ctors.zip alts).mapM fun (cn, alt) => do
      let some (.ctorInfo cv) := (← getEnv).find? cn | unreachable!
      forallBoundedTelescope (← inferType alt) cv.numFields fun ys _ => do
        let y := mkAppN (mkConst cn xT.getAppFn.constLevels!) (xT.getAppArgs ++ ys)
        -- what the value is, for recursion on a smaller one
        withLocalDeclD `is (← mkEq x y) fun is => do
        withLocalDeclD `h (evT c ρ (qE s) (← mkEnc y)) fun h => do
          let vs ← (← dataOf cn ys.toList).mapM mkEnc
          let (xs, b) := arms[cv.cidx]!
          let v ← mkEnc (mkAppN app.getAppFn (args.set! m y))
          let hb ← prove c (mkEnv (xs.zip vs) ρ) b (alt.beta ys)
          mkLambdaFVars (ys ++ #[is, h]) (mkCase c ty ρ (qE s) cv.cidx vs arms v (← inParts c ρ (qE s) (← conEq? y) h) hb)
    let ls := if ls.length > iv.levelParams.length then .zero :: ls.tail! else ls
    let params := args.extract 0 iv.numParams
    return mkApp2 (mkAppN (mkConst k ls) (params ++ #[motive, x] ++ minors.toArray)) (← mkEqRefl x) hs
  | .call g ts, .call _ args =>
    let some fn := c.fns.find? (·.name == g) | throwError "unknown core function {g}"
    let (_, caps, dyn) ← split args
    -- captures are read back from the function's own application
    let xs ← callArgs fn e caps dyn
    let (hs, vs) ← proves c ρ ts xs
    let body ← proofOf c fn xs
    return mkAppN (mkConst ``Ev.call) #[c.o, c.P, ρ, mkStrLit g, mkL (mkConst ``E) (ts.map qE), vs, qNames fn.params,
      qE fn.code, ve, hs, (← found c g), natRfl xs.length, body]
  | _, _ =>
    let tt := match t with | .var x => s!"var {x}" | .lit _ => "lit" | .let_ .. => "let" | .con .. => "con" | .field .. => "field" | .call f _ => s!"call {f}" | .prim .. => "prim" | .case .. => "case" | .host .. => "host"
    let vt := match v with | .nat _ => "nat" | .str _ => "str" | .int _ => "int" | .let_ .. => "let" | .ctor .. => "ctor" | .prim .. => "prim" | .ite .. => "ite" | .dite .. => "dite" | .cases .. => "cases" | .proj .. => "proj" | .call f _ => s!"call {f}" | .host .. => "host"
    throwError "the code ({tt}: {dbgE t}) and the term ({vt}) differ at{indentExpr e}"

partial def proveCond (c : PCtx) (ρ : Expr) (s : E) (p inst : Expr) : MetaM Expr := do
  if let some (_, b, tt) := p.eq? then
    if tt.isConstOf ``Bool.true then
      return mkAppN (mkConst ``Ev.eqTrue) #[c.o, c.P, ρ, qE s, b, inst, ← prove c ρ s b]
  prove c ρ s (mkApp2 (mkConst ``Decidable.decide) p inst)

partial def proves (c : PCtx) (ρ : Expr) (ts : List E) (es : List Expr) : MetaM (Expr × Expr) := do
  match ts, es with
  | t :: ts, e :: es =>
    let h ← prove c ρ t e
    let (hs, vs) ← proves c ρ ts es
    let v ← encC c e
    return (mkAppN (mkConst ``Evs.cons) #[c.o, c.P, ρ, qE t, mkL (mkConst ``E) (ts.map qE), v, vs, h, hs],
      mkApp3 (mkConst ``List.cons [0]) (mkConst ``V) v vs)
  | _, _ => return (mkApp3 (mkConst ``Evs.nil) c.o c.P ρ, mkApp (mkConst ``List.nil [0]) (mkConst ``V))
end

/-- `∀ args, Ev P [params = enc args] code (enc (f args))` -/
def statement (c : PCtx) (fn : Fn) : MetaM Expr :=
  lambdaTelescope fn.lean fun xs app => withCbs c xs fun c extra => do
    let ρ := mkEnv (fn.params.zip (← xs.toList.mapM (encC c))) envNil
    mkForallFVars (xs ++ extra) (evT c ρ (qE fn.code) (← mkEnc app))

/-- The body's proof at `xs`, carried from the unfolded right-hand side to the call. -/
def bodyProof (c : PCtx) (fn : Fn) (xs : Array Expr) : MetaM Expr := do
  let eqn := fn.eqn.beta xs
  let some (ty, lhs, rhs) := (← instantiateMVars (← inferType eqn)).eq? | unreachable!
  let ρ := mkEnv (fn.params.zip (← xs.toList.mapM (encC c))) envNil
  let p ← prove c ρ fn.code rhs
  let motive ← withLocalDeclD `z ty fun z => do mkLambdaFVars #[z] (evT c ρ (qE fn.code) (← mkEnc z))
  transport ty lhs rhs motive eqn p

/-- The sizes of a function's arguments, and of two at a time. -/
def sizesOf (fn : Fn) : MetaM (List Expr) := do
  let nat := mkConst ``Nat
  lambdaTelescope fn.lean fun xs _ => do
    let ms ← xs.toList.filterMapM fun x => do
      let t ← whnf (← inferType x)
      if t.isConstOf ``Nat then return some x
      else if t.isConstOf ``Int then return some (mkApp (mkConst ``Int.natAbs) x)
      else if t.isAppOf ``List then return some (← mkAppM ``List.length #[x])
      else if t.isAppOf ``Array then return some (← mkAppM ``Array.size #[x])
      else match t.getAppFn.constName?.bind (← getEnv).find? with
        -- (a type with fields of its own: Lean's own measure of it)
        | some (.inductInfo iv) => if iv.isRec then return some (← mkAppM ``sizeOf #[x]) else return none
        | _ => return none
    let two := ms.flatMap fun a => (ms.filter (· != a)).map fun b => mkApp2 (mkConst ``Nat.add) a b
    let _ := nat
    (ms ++ two.take 6).mapM fun m => mkLambdaFVars xs m
/-- The size that Lean itself showed a recursive function by: what `termination_by` says, or what Lean found (`n - i`, of one that
counts up to `n`). -/
def ownSize (fn : Fn) : MetaM (List Expr) := lambdaTelescope fn.lean fun xs app => do
  let mut e := app
  -- (the function, and the one of all its arguments as one that Lean makes of it)
  for _ in [0:4] do
    if e.isAppOf ``WellFounded.Nat.fix && e.getAppNumArgs == 5 then
      return [← mkLambdaFVars xs (← whnfCore (mkApp (e.getArg! 2) (e.getArg! 4)))]
    let .const f us := e.getAppFn | return []
    -- (a loop that makes a list ends as the function does that it is made of: `consLoop?`)
    if let .str g "small_onto" := f then e := mkAppN (mkConst g us) e.getAppArgs.pop; continue
    let some i := (← getEnv).find? f | return []
    unless i.hasValue do return []
    e := (i.instantiateValueLevelParams! us).beta e.getAppArgs
  return []
/-- Lean's own sizes of a function's arguments that have a type made of itself inside: with these a list of trees is smaller than
the tree that has it. -/
def wholeSizes (fn : Fn) : MetaM (List Expr) := lambdaTelescope fn.lean fun xs _ => do
  let ms ← xs.toList.filterM fun x => do
    let env ← getEnv
    return (← inferType x).getUsedConstants.any fun c => match env.find? c with
      | some (.inductInfo iv) => iv.isRec && ![``Nat, ``List].contains c
      | _ => false
  ms.mapM fun x => do mkLambdaFVars xs (← mkAppM ``sizeOf #[x])

/-- Functions that call each other: one induction for all of them, on a size of each one's arguments, where of two of the
same size the one that comes first (or last) is the smaller. `∀ k, P k`, with `P k` their statements for sizes under `k`, and
each one's size. -/
def together (c : PCtx) (fns : List Fn) : MetaM (Expr × Expr × List Expr) := do
  for fn in fns do
    if (← lambdaTelescope fn.lean fun xs _ => xs.anyM isCb) then
      throwError "{fn.name} takes a function as a parameter and is recursive with another function: recurse on a part of an argument of an inductive type, in a function of its own"
  let nat := mkConst ``Nat
  let ns ← fns.mapM fun fn => lambdaTelescope fn.lean fun xs _ => return xs.size
  let families := [← fns.mapM wholeSizes, ← fns.mapM sizesOf]
  let stmts ← fns.mapM (statement c)
  let mut err := m!"no argument gets smaller"
  for (sizes, i) in families.flatMap fun sizes => (List.range ((sizes.map List.length).foldl max 0)).map (sizes, ·) do
    for up in [true, false] do
      let s ← saveState
      try
        let μs ← (fns.zip sizes).zipIdx.mapM fun ((fn, ms), j) => lambdaTelescope fn.lean fun xs _ => do
          let m := match ms[min i (ms.length - 1)]? with | some m => m.beta xs | none => mkRawNatLit 0
          let rank := if up then j else fns.length - 1 - j
          mkLambdaFVars xs (← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[m, mkNatLit fns.length], mkNatLit rank])
        let under (k : Expr) : MetaM (List Expr) := ((ns.zip stmts).zip μs).mapM fun ((n, stmt), μ) =>
          forallBoundedTelescope stmt n fun xs b => do mkForallFVars xs (← mkArrow (← mkAppM ``LT.lt #[μ.beta xs, k]) b)
        let conj : List Expr → Expr := fun ps => ps.dropLast.foldr (fun p q => mkApp2 (mkConst ``And) p q) ps.getLast!
        let intro_ (ps hs : List Expr) : MetaM Expr := do
          let mut pf := hs.getLast!
          for h in hs.dropLast.reverse do pf ← mkAppM ``And.intro #[h, pf]
          let _ := ps
          return pf
        let rec at_ (pf : Expr) (j m : Nat) : MetaM Expr := do
          match j, m with
          | _, 0 | _, 1 => return pf
          | 0, _ => mkAppM ``And.left #[pf]
          | j + 1, m + 1 => do at_ (← mkAppM ``And.right #[pf]) j m
        let P ← withLocalDeclD `k nat fun k => do mkLambdaFVars #[k] (conj (← under k))
        let zero ← intro_ [] (← ((ns.zip stmts).zip μs).mapM fun ((n, stmt), μ) =>
          forallBoundedTelescope stmt n fun xs b => do
            withLocalDeclD `h (← mkAppM ``LT.lt #[μ.beta xs, mkRawNatLit 0]) fun h => do
              mkLambdaFVars (xs.push h) (← mkAppOptM ``absurd #[none, some b, some h, some (← mkAppM ``Nat.not_lt_zero #[μ.beta xs])]))
        let succ ← withLocalDeclD `k nat fun k => do
          withLocalDeclD `ih (P.beta #[k]) fun ih => do
            let hs ← (((fns.zip ns).zip stmts).zip μs).mapM fun (((fn, n), stmt), μ) =>
              forallBoundedTelescope stmt n fun xs _ => do
                withLocalDeclD `h (← mkAppM ``LT.lt #[μ.beta xs, mkApp (mkConst ``Nat.succ) k]) fun h => do
                  let ihs ← ((ns.zip stmts).zip μs).zipIdx.mapM fun (((n, stmt), μ'), j) =>
                    forallBoundedTelescope stmt n fun ys _ => do
                      withLocalDeclD `h' (← mkAppM ``LT.lt #[μ'.beta ys, μ.beta xs]) fun h' => do
                        mkLambdaFVars (ys.push h') (mkApp (mkAppN (← at_ ih j fns.length) ys)
                          (← mkAppM ``Nat.lt_of_lt_of_le #[h', ← mkAppM ``Nat.le_of_lt_succ #[h]]))
                  let rec go (c : PCtx) (is : List Expr) : List (Fn × Expr) → MetaM Expr
                    | [] => do mkLetFVars is.toArray (← bodyProof c fn xs)
                    | (g, i) :: r => do
                      withLetDecl `smaller (← inferType i) i fun x => do
                        go { c with thms := c.thms.insert g.name (.inr [x]) } (is ++ [x]) r
                  mkLambdaFVars (xs.push h) (← go c [] (fns.zip ihs))
            mkLambdaFVars #[k, ih] (← intro_ [] hs)
        let all ← withLocalDeclD `k nat fun k => do mkLambdaFVars #[k] (mkAppN (mkConst ``Nat.rec [.zero]) #[P, zero, succ, k])
        let ty ← withLocalDeclD `k nat fun k => do mkForallFVars #[k] (P.beta #[k])
        return (← instantiateMVars all, ← instantiateMVars ty, μs)
      catch e => s.restore; smallLog s!"{fns.map (·.name)}: {← e.toMessageData.toString}"; err := e.toMessageData
  -- a `for` or a fold is a function of its own: with the function whose body it is in, when that calls itself from inside
  let loops ← fns.filterM fun fn => lambdaTelescope fn.lean fun _ b => do
    let some n := b.getAppFn.constName? | return false
    return (`Leanto.Core.Loop).isPrefixOf n || n == ``List.foldl
  let own := fns.filter fun fn => !loops.any (·.name == fn.name)
  if !loops.isEmpty && !own.isEmpty then
    throwError "{", ".intercalate (own.map (·.name))} calls itself from inside a loop (`for`, `foldl`). The loop is a function of its own, and leanto can't show that the two end. If the call has the same arguments at every turn, make it before the loop (`let r := f n`) and use `r` in the loop; if not, leanto can't translate this\n{err}"
  throwError "{fns.map (·.name)}: {err}"

/-- The proof for the `j`-th of them, from the theorem `g : ∀ k, P k`. -/
def oneOf (c : PCtx) (g : Expr) (fns : List Fn) (μs : List Expr) (j : Nat) : MetaM Expr := do
  let fn := fns[j]!
  lambdaTelescope fn.lean fun xs _ => do
    let m := μs[j]!.beta xs
    let _ := c
    let mut pf := mkApp g (mkApp (mkConst ``Nat.succ) m)
    let mut t ← inferType pf
    for _ in [0:j] do
      pf ← mkAppM ``And.right #[pf]
    if j + 1 < fns.length then pf ← mkAppM ``And.left #[pf]
    t ← inferType pf
    let _ := t
    mkLambdaFVars xs (mkApp (mkAppN pf xs) (← mkAppM ``Nat.lt_succ_self #[m]))

partial def callsOf : E → List String
  | .call f ts => f :: ts.flatMap callsOf
  | .let_ _ a b => callsOf a ++ callsOf b
  | .con _ _ ts | .prim _ ts => ts.flatMap callsOf
  | .host g ts => callsOf g ++ ts.flatMap callsOf
  | .case _ s arms => callsOf s ++ arms.flatMap fun (_, b) => callsOf b
  | .field _ _ s => callsOf s
  | _ => []
/-- What each function calls. -/
def callGraph (fns : Array Fn) : Std.HashMap String (List String) :=
  .ofList (fns.toList.map fun f => (f.name, (callsOf f.code).eraseDups))
/-- The functions that call each other with each function, in order, with itself. -/
def callGroups (fns : Array Fn) : Std.HashMap String (List Fn) := Id.run do
  let graph := callGraph fns
  let mut group : Std.HashMap String Nat := {}
  for c in Lean.SCC.scc (fns.toList.map (·.name)) (graph.getD · []), i in [0:fns.size + graph.size + 1] do
    for f in c do group := group.insert f i
  let mut members : Std.HashMap Nat (List Fn) := {}
  for fn in fns.reverse do
    let i := group.getD fn.name 0
    members := members.insert i (fn :: members.getD i [])
  return .ofList (fns.toList.map fun fn => (fn.name, members.getD (group.getD fn.name 0) [fn]))

/-- Recursion that isn't on a part of an argument: induction on the size of an argument, or the sizes of two. -/
def bySize (c : PCtx) (fn : Fn) : MetaM Expr := do
  let nx ← lambdaTelescope fn.lean fun xs _ => return xs.size
  let ncb ← lambdaTelescope fn.lean fun xs _ => return (← xs.filterM isCb).size
  -- the parameters, then for each host function its number and that the oracle agrees with it
  let n := nx + 2 * ncb
  let mut err := m!"no argument gets smaller"
  let nat := mkConst ``Nat
  for μ in (← sizesOf fn) ++ (← ownSize fn) do
    let s ← saveState
    try
      let stmt ← statement c fn
      -- `P k`: the statement wherever the size is less than `k`
      let P ← withLocalDeclD `k nat fun k => do
        forallBoundedTelescope stmt n fun all b => do
          mkLambdaFVars #[k] (← mkForallFVars all (← mkArrow (← mkAppM ``LT.lt #[μ.beta (all.extract 0 nx), k]) b))
      let zero ← forallBoundedTelescope stmt n fun all b => do
        withLocalDeclD `h (← mkAppM ``LT.lt #[μ.beta (all.extract 0 nx), mkRawNatLit 0]) fun h => do
          mkLambdaFVars (all.push h) (← mkAppOptM ``absurd #[none, some b, some h, some (← mkAppM ``Nat.not_lt_zero #[μ.beta (all.extract 0 nx)])])
      let succ ← withLocalDeclD `k nat fun k => do
        withLocalDeclD `ih (P.beta #[k]) fun ih => do
          forallBoundedTelescope stmt n fun all _ => do
            let xs := all.extract 0 nx
            withLocalDeclD `h (← mkAppM ``LT.lt #[μ.beta xs, mkApp (mkConst ``Nat.succ) k]) fun h => do
              let ih' ← forallBoundedTelescope stmt n fun ys _ => do
                withLocalDeclD `h' (← mkAppM ``LT.lt #[μ.beta (ys.extract 0 nx), μ.beta xs]) fun h' => do
                  mkLambdaFVars (ys.push h') (mkApp (mkAppN ih ys) (← mkAppM ``Nat.lt_of_lt_of_le #[h', ← mkAppM ``Nat.le_of_lt_succ #[h]]))
              let c' ← cbsOf c xs (all.extract nx n)
              let pf ← withLetDecl `smaller (← inferType ih') ih' fun i => do
                mkLetFVars #[i] (← bodyProof { c' with thms := c.thms.insert fn.name (.inr [i]) } fn xs)
              mkLambdaFVars #[k, ih] (← mkLambdaFVars (all.push h) pf)
      let all := fun k => mkAppN (mkConst ``Nat.rec [.zero]) #[P, zero, succ, k]
      return ← instantiateMVars (← forallBoundedTelescope stmt n fun al _ => do
        let xs := al.extract 0 nx
        mkLambdaFVars al (mkApp (mkAppN (all (mkApp (mkConst ``Nat.succ) (μ.beta xs))) al) (← mkAppM ``Nat.lt_succ_self #[μ.beta xs])))
    catch e => s.restore; err := e.toMessageData
  throwError "{fn.name}: {err}"

def proveFn (c : PCtx) (fn : Fn) : MetaM Expr := do
  unless fn.recursive do
    return ← lambdaTelescope fn.lean fun xs _ => withCbs c xs fun c extra => do mkLambdaFVars (xs ++ extra) (← bodyProof c fn xs)
  -- structural recursion: induction on each argument of an inductive type in turn, last first
  let nx ← lambdaTelescope fn.lean fun xs _ => return xs.size
  let ncb ← lambdaTelescope fn.lean fun xs _ => return (← xs.filterM isCb).size
  let n := nx + 2 * ncb
  let mut err := m!"no argument to do induction on"
  for j in (List.range nx).reverse do
    let s ← saveState
    try
      let stmt ← statement c fn
      let goal ← mkFreshExprMVar stmt
      let (xs, g) ← goal.mvarId!.introN n
      let others := (xs.toList.eraseIdx j).toArray
      let (_, g) ← g.revert others
      let x := xs[j]!
      let t ← g.withContext do whnf (← x.getType)
      let .const ind _ := t.getAppFn | continue
      let some (.inductInfo iv) := (← getEnv).find? ind | continue
      unless iv.isRec && !iv.isNested && iv.all.length == 1 do continue
      let subs ← g.induction x (mkRecName ind)
      for sub in subs, cn in iv.ctors do
        let (ys, g) ← sub.mvarId.introN (n - 1)
        g.withContext do
          let some (.ctorInfo cv) := (← getEnv).find? cn | unreachable!
          let major := mkAppN (mkAppN (mkConst cn t.getAppFn.constLevels!) t.getAppArgs)
            (sub.fields.extract 0 cv.numFields)
          let ys := ys.map mkFVar
          -- the parameters, then for each host function its number and that the oracle agrees with it
          let args := (ys.toList.take j ++ [major] ++ (ys.toList.drop j).take (nx - 1 - j)).toArray
          let extra := (ys.toList.drop (nx - 1)).toArray
          let ihs ← sub.fields.toList.filterM fun f => do isProp (← inferType f)
          let c' ← cbsOf c args extra
          g.assign (← bodyProof { c' with thms := c.thms.insert fn.name (.inr ihs) } fn args)
      return ← instantiateMVars goal
    catch e => s.restore; err := e.toMessageData
  try bySize c fn catch e => throwError "{fn.name}: {err}\nand by size: {e.toMessageData}"

/-- Adds the theorem `n`: the names of `P`, a constant that is a list of pairs with these names, differ. -/
def addNames (n : Name) (α P : Expr) (names : List String) : MetaM Unit := do
  let tP := mkApp2 (mkConst ``Prod [0, 0]) tStr α
  let l := mkApp4 (mkConst ``List.map [0, 0]) tP tStr (.lam `p tP (mkApp3 (mkConst ``Prod.fst [0, 0]) tStr α (.bvar 0)) .default) P
  let hn := rflOf (mkApp (mkConst ``List [0]) tStr) l
  let hd := rflOf (mkConst ``Bool) (mkConst ``Bool.true)
  withOptions (Elab.async.set · false) do
    Kernel.addThm { name := n, levelParams := [], type := mkApp2 (mkConst ``List.Nodup [0]) tStr l
                    value := mkApp4 (mkConst ``Names.nodup_of) l (toExpr (names.map (·.toList))) hn hd }

/-- `P.lookup f = some a`: `(f, a)` is at `i`, and the names of `P` differ (`names`, by `addNames`). -/
def lookupAt (names : Name) (α P : Expr) (i : Nat) (f : String) (a : Expr) : Expr :=
  let tP := mkApp2 (mkConst ``Prod [0, 0]) tStr α
  mkAppN (mkConst ``Names.lookup_at) #[α, P, mkConst names, mkRawNatLit i, mkStrLit f, a,
    rflOf (mkApp (mkConst ``Option [0]) tP) (mkApp2 (mkConst ``Option.some [0]) tP (mkApp4 (mkConst ``Prod.mk [0, 0]) tStr α (mkStrLit f) a))]

/-- The theorem that `P.lookup` finds the program's `i`th function (`proveAll` adds it). -/
def foundName (base : Name) (i : Nat) : Name := .num (base ++ `found) i

/-- `x`, which proves something of `fn`; an error of it in terms of what its user wrote. -/
def forUser {α : Type} (fn : Fn) (x : MetaM α) : MetaM α := do
  try x catch e =>
    let (f, given) ← lambdaTelescope fn.lean fun _ b => return (b.getAppFn.constName?.getD .anonymous, ← givenFunction b.getAppArgs)
    if ofLean (← getEnv) f && !given then throw (inLibrary f e)
    if fn.recursive && ((← e.toMessageData.toString).splitOn "the code (").length > 1 then
      throwError "{f}: leanto has no proof for recursion like this. A function can call itself on a part of an argument, or on one with a smaller number or size (`termination_by n`), but not on a pair of which the first or the second is smaller (`termination_by (m, n)`)"
    throw e

/-- The program as a constant, and each function's theorem. -/
def proveAll (base : Name) (st : St) (log : Bool) : MetaM Unit := do
  let prog := mkL (mkApp2 (mkConst ``Prod [0, 0]) tStr tArm) <| st.fns.toList.map fun fn =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) tStr tArm (mkStrLit fn.name) (qArm fn.params (qE fn.code))
  addDecl <| .defnDecl { name := base ++ `prog, levelParams := [], type := mkConst ``Prog, value := prog
                         hints := .abbrev, safety := .safe }
  -- every theorem is stated for any oracle: `o` is a variable that each one is abstracted over
  withLocalDeclD `o (mkConst ``Oracle) fun o => do
  let P := mkConst (base ++ `prog)
  let mut found := {}
  let t0 ← IO.monoMsNow
  let names := Name.num (base ++ `names) 0
  addNames names tArm P (st.fns.toList.map (·.name))
  for fn in st.fns, i in [0:st.fns.size] do
    let value := lookupAt names tArm P i fn.name (qArm fn.params (qE fn.code))
    withOptions (Elab.async.set · false) do
      Kernel.addThm { name := foundName base i, levelParams := [], type := ← inferType value, value }
    found := found.insert fn.name (mkConst (foundName base i))
  smallLog s!"found {st.fns.size} functions in {(← IO.monoMsNow) - t0} ms"
  let mut c : PCtx := { o, P, fns := st.fns, thms := {}, found }
  let mut joint : Std.HashMap String (Name × List Fn × List Expr) := {}
  -- those that call each other wait for the last of them
  let groups := callGroups st.fns
  let seen ← IO.mkRef ({} : NameHashSet)
  let order := st.fns.toList.flatMap fun fn =>
    let g := groups.getD fn.name [fn]
    if g.length == 1 then [fn] else if g.getLast?.map (·.name) == some fn.name then g else []
  for fn in order do
    -- the limit is for one function, not for the program
    let t0 ← IO.monoMsNow
    let ty ← instantiateMVars (← statement c fn)
    let group := groups.getD fn.name [fn]
    if group.length > 1 && !joint.contains fn.name then
      let (pf, gty, μs) ← forUser fn <| withCurrHeartbeats do together c group
      let n := base ++ .mkSimple s!"{fn.name}_together"
      withOptions (Elab.async.set · false) do
        withCurrHeartbeats do Kernel.addThm { name := n, levelParams := [], type := ← mkForallFVars #[o] gty, value := ← mkLambdaFVars #[o] pf }
      for g in group do joint := joint.insert g.name (n, group, μs)
    let pf ← forUser fn <| withCurrHeartbeats do instantiateMVars (← match joint[fn.name]? with
      | some (n, group, μs) => oneOf c (mkApp (mkConst n) o) group μs (group.findIdx (·.name == fn.name))
      | none => proveFn c fn)
    let t1 ← IO.monoMsNow
    smallLog s!"{fn.name}: made in {t1 - t0} ms"
    let n := base ++ fn.name.toName
    -- checked now, so that nothing is reported proved before the kernel has accepted it
    withOptions (Elab.async.set · false) do
      forUser fn <| withCurrHeartbeats do Kernel.addThm { name := n, levelParams := [], type := ← mkForallFVars #[o] ty, value := ← mkLambdaFVars #[o] pf }
    smallLog s!"{fn.name}: checked in {(← IO.monoMsNow) - t1} ms"
    c := { c with thms := c.thms.insert fn.name (.inl (mkApp (mkConst n) o)) }
    if let some a ← Kernel.badAxiom seen n then throwError "{n} depends on {a}"
    if log then logInfo m!"proved {n}\n  {ty}\n  axioms: {(← collectAxioms n).toList}"

end Leanto.Frontend
