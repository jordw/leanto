import Lean
import Small.Core
/-!
# Translate and prove (trial, step 1)

`#small f` translates `f`, and what it calls, to the core, and adds for each
function the theorem that its core code evaluates to what the Lean function
returns. Two passes over the same view of the Lean term: `gen` writes the
code; `prove` walks code and term together, one rule per form. Neither is
trusted: the kernel checks the theorem.
-/
namespace Small
open Lean Meta Elab Command

/-! ## Quoting -/

partial def qV : V → Expr
  | .nat n => mkApp (mkConst ``V.nat) (mkRawNatLit n)
  | .str s => mkApp (mkConst ``V.str) (mkStrLit s)
  | .con t vs => mkApp2 (mkConst ``V.con) (mkRawNatLit t) (qList (mkConst ``V) (vs.map qV))
where qList (α : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x r => mkApp3 (mkConst ``List.cons [0]) α x r) (mkApp (mkConst ``List.nil [0]) α)

def mkL (α : Expr) (xs : List Expr) : Expr := qV.qList α xs
def tStr := mkConst ``String
def tArm : Expr := mkApp2 (mkConst ``Prod [0, 0]) (mkApp (mkConst ``List [0]) tStr) (mkConst ``E)
def qNames (xs : List String) : Expr := mkL tStr (xs.map mkStrLit)
def qArm (xs : List String) (b : Expr) : Expr :=
  mkApp4 (mkConst ``Prod.mk [0, 0]) (mkApp (mkConst ``List [0]) tStr) (mkConst ``E) (qNames xs) b

partial def qE : E → Expr
  | .var x => mkApp (mkConst ``E.var) (mkStrLit x)
  | .lit v => mkApp (mkConst ``E.lit) (qV v)
  | .let_ x e b => mkApp3 (mkConst ``E.let_) (mkStrLit x) (qE e) (qE b)
  | .con t es => mkApp2 (mkConst ``E.con) (mkRawNatLit t) (mkL (mkConst ``E) (es.map qE))
  | .call f es => mkApp2 (mkConst ``E.call) (mkStrLit f) (mkL (mkConst ``E) (es.map qE))
  | .natLt a b => mkApp2 (mkConst ``E.natLt) (qE a) (qE b)
  | .natEq a b => mkApp2 (mkConst ``E.natEq) (qE a) (qE b)
  | .natAdd a b => mkApp2 (mkConst ``E.natAdd) (qE a) (qE b)
  | .natMul a b => mkApp2 (mkConst ``E.natMul) (qE a) (qE b)
  | .case e arms => mkApp2 (mkConst ``E.case) (qE e) (mkL tArm (arms.map fun (xs, b) => qArm xs (qE b)))

/-! ## The view of a Lean term both passes share -/

inductive View where
  | nat (n : Nat) | str (s : String)
  | let_ (n : Name) (ty v b : Expr)
  | ctor (i : Nat) (fields : List Expr)
  /-- `natLt`, … -/
  | prim (op : String) (a b : Expr)
  /-- `if c then x else y`; `c` is `b = true` when `eqTrue` -/
  | ite (c inst x y : Expr)
  /-- `T.casesOn`: the whole application, the scrutinee's argument index, the alternatives -/
  | cases (app : Expr) (major : Nat) (ctors : List Name) (alts : List Expr)
  | proj (e : Expr) (ctor : Name) (i : Nat)
  | call (f : Name) (args : Array Expr)

def isNat (t : Expr) : MetaM Bool := return (← whnf t).isConstOf ``Nat

partial def view (e : Expr) : MetaM View := do
  let e := e.consumeMData.headBeta
  match e with
  | .lit (.natVal n) => return .nat n
  | .lit (.strVal s) => return .str s
  | .letE n ty v b _ => return .let_ n ty v b
  | .proj t i x =>
    let some (.inductInfo iv) := (← getEnv).find? t | throwError "projection of {t}"
    return .proj x iv.ctors.head! i
  | _ =>
  let .const c _ := e.getAppFn | throwError "no rule for{indentExpr e}"
  let args := e.getAppArgs
  let env ← getEnv
  match c, args with
  | ``OfNat.ofNat, #[t, .lit (.natVal n), _] => if ← isNat t then return .nat n
  | ``ite, #[_, p, inst, x, y] => return .ite p inst x y
  | ``Decidable.decide, #[p, _] =>
    match p.getAppFnArgs with
    | (``LT.lt, #[t, _, a, b]) => if ← isNat t then return .prim "natLt" a b
    | (``Eq, #[t, a, b]) => if ← isNat t then return .prim "natEq" a b
    | _ => pure ()
    throwError "no rule for the condition{indentExpr p}"
  | ``BEq.beq, #[t, _, a, b] => if ← isNat t then return .prim "natEq" a b
  | ``HAdd.hAdd, #[t, _, _, _, a, b] => if ← isNat t then return .prim "natAdd" a b
  | ``HMul.hMul, #[t, _, _, _, a, b] => if ← isNat t then return .prim "natMul" a b
  | _, _ => pure ()
  if let some (.ctorInfo cv) := env.find? c then
    return .ctor cv.cidx (args.toList.drop cv.numParams)
  if let some pi ← getProjectionFnInfo? c then
    unless pi.fromClass do
      if args.size == pi.numParams + 1 then return .proj args.back! pi.ctorName pi.i
  if isCasesOnRecursor env c then
    let some (.inductInfo iv) := env.find? c.getPrefix | throwError "casesOn of {c}"
    let m := iv.numParams + 1 + iv.numIndices
    let alts := args.toList.drop (m + 1)
    if args.size > m + 1 + iv.numCtors then  -- extra arguments: push them into the alternatives
      throwError "casesOn applied to more arguments{indentExpr e}"
    return .cases e m iv.ctors alts
  -- `T.rec` of a type that isn't recursive is `T.casesOn` with its arguments in another order
  if let some (.recInfo rv) := env.find? c then
    if let some (.inductInfo iv) := env.find? c.getPrefix then
      unless iv.isRec do
        let np := rv.numParams + 1
        let m := np + rv.numMinors + rv.numIndices
        if args.size == m + 1 then
          return ← view (mkAppN (mkConst (mkCasesOnName c.getPrefix) e.getAppFn.constLevels!)
            (args.extract 0 np ++ args.extract (np + rv.numMinors) (m + 1) ++ args.extract np (np + rv.numMinors)))
  if (← getMatcherInfo? c).isSome then
    let some e' ← delta? e | throwError "matcher {c}"
    return ← view e'.headBeta
  -- a definition: a function of its own if its unfolding theorem exists and it isn't a small wrapper
  if let some e' ← unfoldSmall? e then return ← view e'
  return .call c args
where
  /-- Bool connectives and instance methods are unfolded in place. -/
  unfoldSmall? (e : Expr) : MetaM (Option Expr) := do
    let .const c _ := e.getAppFn | return none
    if [``or, ``and, ``not, ``Bool.or, ``Bool.and, ``Bool.not].contains c then
      return (← delta? e).map (·.headBeta)
    if let some e' ← unfoldProjInst? e then return some e'.headBeta
    return none

/-- The arguments of a call that stay in the code: not types, instances, proofs or functions. -/
def isStatic (a : Expr) : MetaM Bool := do
  let t ← whnf (← inferType a)
  return t.isSort || t.isForall || (← isProp t) || (← isClass? t).isSome

structure Fn where
  name : String
  /-- the Lean function applied to its static arguments, as a function of captures and the others -/
  lean : Expr
  /-- `rhs`: the unfolded body, of the same arguments; `eq : lean args = rhs args` -/
  eqn : Expr
  params : List String
  code : E
  recursive : Bool
  deriving Inhabited

structure St where
  fns : Array Fn := #[]
  /-- being translated: Lean function, static arguments, name, captures -/
  stack : List (Name × Array (Option Expr) × String × Array Expr) := []
  recs : NameSet := {}
  n : Nat := 0

abbrev M := StateRefT St MetaM
abbrev Ctx := List (Expr × String)

def fresh (n : Name) : M String := do
  let k := (← get).n
  modify fun s => { s with n := k + 1 }
  return s!"{n.eraseMacroScopes}_{k}"

/-- The static part of a call's arguments, the free variables it captures, and the rest. -/
def split (args : Array Expr) : MetaM (Array (Option Expr) × Array Expr × Array Expr) := do
  let mut st := #[]; let mut dyn := #[]; let mut caps := #[]
  for a in args do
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

mutual
partial def gen (ρ : Ctx) (e : Expr) : M E := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  if let some (_, x) := ρ.find? (·.1 == e) then return .var x
  match ← view e with
  | .nat n => return .lit (.nat n)
  | .str s => return .lit (.str s)
  | .let_ n ty v b =>
    let v' ← gen ρ v
    let x ← fresh n
    withLocalDeclD n ty fun y => return .let_ x v' (← gen ((y, x) :: ρ) (b.instantiate1 y))
  | .ctor i fs => return .con i (← fs.mapM (gen ρ))
  | .prim op a b =>
    let a ← gen ρ a; let b ← gen ρ b
    return match op with
      | "natLt" => .natLt a b | "natEq" => .natEq a b | "natAdd" => .natAdd a b | _ => .natMul a b
  | .ite c inst x y =>
    let c ← match c.eq? with
      | some (_, b, t) => if t.isConstOf ``Bool.true then gen ρ b else gen ρ (mkApp2 (mkConst ``Decidable.decide) c inst)
      | none => gen ρ (mkApp2 (mkConst ``Decidable.decide) c inst)
    return .case c [([], ← gen ρ y), ([], ← gen ρ x)]
  | .cases app m ctors alts =>
    let s ← gen ρ app.getAppArgs[m]!
    let arms ← (ctors.zip alts).mapM fun (c, alt) => do
      let some (.ctorInfo cv) := (← getEnv).find? c | unreachable!
      forallBoundedTelescope (← inferType alt) cv.numFields fun ys _ => do
        let xs ← ys.toList.mapM fun y => do fresh (← y.fvarId!.getUserName)
        return (xs, ← gen (ys.toList.zip xs ++ ρ) (alt.beta ys))
    return .case s arms
  | .proj x c i =>
    let some (.ctorInfo cv) := (← getEnv).find? c | unreachable!
    let s ← gen ρ x
    let xs ← (List.range cv.numFields).mapM fun _ => fresh `f
    return .case s [(xs, .var xs[i]!)]
  | .call f args =>
    let (st, caps, dyn) ← split args
    let g ← fnFor f st caps dyn
    return .call g ((← caps.toList.mapM (gen ρ)) ++ (← dyn.toList.mapM (gen ρ)))

/-- The core function of `f` at static arguments `st`, translating it if it is new. -/
partial def fnFor (f : Name) (st : Array (Option Expr)) (caps dyn : Array Expr) : M String := do
  for (f', st', g, _) in (← get).stack do
    if f == f' then
      if ← sameStatic st st' then
        modify fun s => { s with recs := s.recs.insert g.toName }
        return g
  let some eqn ← getUnfoldEqnFor? f (nonRec := true) | throwError "no unfolding theorem for {f}"
  -- abstract the captures and the dynamic arguments
  let tys ← dyn.mapM fun a => do instantiateMVars (← inferType a)
  let fnTy ← inferType (← mkConstWithFreshMVarLevels f)
  let names ← forallTelescope fnTy fun xs _ => xs.mapM (·.fvarId!.getUserName)
  let dynNames := (Array.range st.size).filter (fun i => st[i]!.isNone) |>.map fun i => names[i]!
  let g ← fresh f
  if caps.isEmpty then
    if let some old := (← get).fns.find? fun h => h.name.startsWith s!"{f}_" && st.all Option.isNone then return old.name
  withLocalDeclsDND (dynNames.zip tys) fun ys => do
    let all := fill st ys
    let app ← mkAppOptM f (all.map some)
    let thm ← mkAppOptM eqn (all.map some)
    let some (_, _, rhs) := (← instantiateMVars (← inferType thm)).eq? | throwError "unfolding theorem of {f}"
    let capNames ← caps.mapM fun c => do fresh (← c.fvarId!.getUserName)
    let yNames ← dynNames.mapM fun n => fresh n
    let old := (← get).stack
    modify fun s => { s with stack := (f, st, g, caps) :: s.stack }
    let code ← gen ((caps ++ ys).toList.zip (capNames ++ yNames).toList) rhs.headBeta
    modify fun s => { s with stack := old }
    let fn : Fn := {
      name := g, lean := ← mkLambdaFVars (caps ++ ys) app, eqn := ← mkLambdaFVars (caps ++ ys) thm
      params := (capNames ++ yNames).toList, code, recursive := (← get).recs.contains g.toName }
    modify fun s => { s with fns := s.fns.push fn }
  return g
end


/-! ## The proof -/

structure PCtx where
  P : Expr
  fns : Array Fn
  /-- each function's theorem, or its induction hypotheses while it is being proved -/
  thms : Std.HashMap String (Expr ⊕ List Expr)

def mkEnc (e : Expr) : MetaM Expr := do
  let t ← inferType e
  mkAppOptM ``Small.enc #[some t, none, some e]

def tBind : Expr := mkApp2 (mkConst ``Prod [0, 0]) tStr (mkConst ``V)
def envCons (x : String) (v ρ : Expr) : Expr :=
  mkApp3 (mkConst ``List.cons [0]) tBind (mkApp4 (mkConst ``Prod.mk [0, 0]) tStr (mkConst ``V) (mkStrLit x) v) ρ
def envNil : Expr := mkApp (mkConst ``List.nil [0]) tBind
def mkEnv (xs : List (String × Expr)) (ρ : Expr) : Expr := xs.foldr (fun (x, v) r => envCons x v r) ρ
def evT (c : PCtx) (ρ t v : Expr) : Expr := mkApp4 (mkConst ``Ev) c.P ρ t v
def rflOf (α a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) α a
def natRfl (n : Nat) : Expr := rflOf (mkConst ``Nat) (mkRawNatLit n)

/-- `Ev.case`, taken at constructor `t` with field values `vs`. -/
def mkCase (c : PCtx) (ρ s : Expr) (t : Nat) (vs : List Expr) (arms : List (List String × E)) (v hs hb : Expr) : Expr :=
  let (xs, b) := arms[t]!
  mkAppN (mkConst ``Ev.case) #[c.P, ρ, s, mkRawNatLit t, mkL (mkConst ``V) vs,
    mkL tArm (arms.map fun (xs, b) => qArm xs (qE b)), qNames xs, qE b, v, hs,
    rflOf (mkApp (mkConst ``Option [0]) tArm) (mkApp2 (mkConst ``Option.some [0]) tArm (qArm xs (qE b))),
    natRfl xs.length, hb]

mutual
/-- A proof of `Ev P ρ ⌜t⌝ (enc e)`. -/
partial def prove (c : PCtx) (ρ : Expr) (t : E) (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  let ve ← mkEnc e
  match t with
  | .var x => return mkAppN (mkConst ``Ev.var) #[c.P, ρ, mkStrLit x, ve,
      rflOf (mkApp (mkConst ``Option [0]) (mkConst ``V)) (mkApp2 (mkConst ``Option.some [0]) (mkConst ``V) ve)]
  | .lit v => return mkApp3 (mkConst ``Ev.lit) c.P ρ (qV v)
  | _ =>
  match t, ← view e with
  | .let_ x tv tb, .let_ _ ty v b =>
    let hv ← prove c ρ tv v
    let hb ← withLocalDeclD `y ty fun y => do
      mkLambdaFVars #[y] (← prove c (envCons x (← mkEnc y) ρ) tb (b.instantiate1 y))
    return mkAppN (mkConst ``Ev.let_) #[c.P, ρ, mkStrLit x, qE tv, qE tb, ← mkEnc v, ve, hv, mkApp hb v]
  | .con i ts, .ctor _ fs =>
    let (hs, vs) ← proves c ρ ts fs
    return mkAppN (mkConst ``Ev.con) #[c.P, ρ, mkRawNatLit i, mkL (mkConst ``E) (ts.map qE), vs, hs]
  | .natLt a b, .prim _ x y => prim c ρ ``Ev.natLt a b x y
  | .natEq a b, .prim _ x y => prim c ρ ``Ev.natEq a b x y
  | .natAdd a b, .prim _ x y => prim c ρ ``Ev.natAdd a b x y
  | .natMul a b, .prim _ x y => prim c ρ ``Ev.natMul a b x y
  | .case s [(_, t0), (_, t1)], .ite p inst x y =>
    let hs ← match p.eq? with
      | some (_, b, tt) =>
        if tt.isConstOf ``Bool.true then
          pure (mkAppN (mkConst ``Ev.eqTrue) #[c.P, ρ, qE s, b, inst, ← prove c ρ s b])
        else prove c ρ s (mkApp2 (mkConst ``Decidable.decide) p inst)
      | none => prove c ρ s (mkApp2 (mkConst ``Decidable.decide) p inst)
    let ty ← inferType e
    let i ← synthInstance (← mkAppM ``Enc #[ty])
    return mkAppN (mkConst ``Ev.ite) #[c.P, ρ, qE s, qE t0, qE t1, ty, i, p, inst, x, y, hs,
      ← prove c ρ t1 x, ← prove c ρ t0 y]
  | .case s arms, .proj x cn i =>
    let some (.ctorInfo cv) := (← getEnv).find? cn | unreachable!
    let .const ind _ := (← whnf (← inferType x)).getAppFn | unreachable!
    let vs ← (List.range cv.numFields).mapM fun j => mkEnc (mkProj ind j x)
    let hs ← prove c ρ s x
    let (xs, b) := arms[0]!
    return mkCase c ρ (qE s) 0 vs arms ve hs (← prove c (mkEnv (xs.zip vs) ρ) b (mkProj ind i x))
  | .case s arms, .cases app m ctors alts =>
    let args := app.getAppArgs
    let x := args[m]!
    let hs ← prove c ρ s x
    -- a scrutinee that is a constructor (the case of an induction): its arm, at its fields
    if let .const k _ := x.getAppFn then
      if let some (.ctorInfo cv) := (← getEnv).find? k then
        let fs := x.getAppArgs.toList.drop cv.numParams
        let vs ← fs.mapM mkEnc
        let (xs, b) := arms[cv.cidx]!
        let hb ← prove c (mkEnv (xs.zip vs) ρ) b (alts[cv.cidx]!.beta fs.toArray)
        return mkCase c ρ (qE s) cv.cidx vs arms ve hs hb
    let .const k ls := app.getAppFn | unreachable!
    let some (.inductInfo iv) := (← getEnv).find? k.getPrefix | unreachable!
    let xT ← inferType x
    let motive ← withLocalDeclD `y xT fun y => do
      mkLambdaFVars #[y] (← mkArrow (evT c ρ (qE s) (← mkEnc y))
        (evT c ρ (qE t) (← mkEnc (mkAppN app.getAppFn (args.set! m y)))))
    let minors ← (ctors.zip alts).mapM fun (cn, alt) => do
      let some (.ctorInfo cv) := (← getEnv).find? cn | unreachable!
      forallBoundedTelescope (← inferType alt) cv.numFields fun ys _ => do
        let y := mkAppN (mkConst cn xT.getAppFn.constLevels!) (xT.getAppArgs ++ ys)
        withLocalDeclD `h (evT c ρ (qE s) (← mkEnc y)) fun h => do
          let vs ← ys.toList.mapM mkEnc
          let (xs, b) := arms[cv.cidx]!
          let v ← mkEnc (mkAppN app.getAppFn (args.set! m y))
          let hb ← prove c (mkEnv (xs.zip vs) ρ) b (alt.beta ys)
          mkLambdaFVars (ys.push h) (mkCase c ρ (qE s) cv.cidx vs arms v h hb)
    let ls := if ls.length > iv.levelParams.length then .zero :: ls.tail! else ls
    let params := args.extract 0 iv.numParams
    return mkApp (mkAppN (mkConst k ls) (params ++ #[motive, x] ++ minors.toArray)) hs
  | .call g ts, .call _ args =>
    let some fn := c.fns.find? (·.name == g) | throwError "unknown core function {g}"
    let (_, caps, dyn) ← split args
    -- captures are read back from the function's own application
    let xs ← callArgs fn e caps dyn
    let (hs, vs) ← proves c ρ ts xs
    let body ← proofOf c fn xs
    return mkAppN (mkConst ``Ev.call) #[c.P, ρ, mkStrLit g, mkL (mkConst ``E) (ts.map qE), vs, qNames fn.params,
      qE fn.code, ve, hs, rflOf (mkApp (mkConst ``Option [0]) tArm)
        (mkApp2 (mkConst ``Option.some [0]) tArm (qArm fn.params (qE fn.code))), natRfl xs.length, body]
  | _, _ => throwError "the code and the term differ at{indentExpr e}"

partial def prim (c : PCtx) (ρ : Expr) (r : Name) (a b : E) (x y : Expr) : MetaM Expr := do
  return mkAppN (mkConst r) #[c.P, ρ, qE a, qE b, x, y, ← prove c ρ a x, ← prove c ρ b y]

partial def proves (c : PCtx) (ρ : Expr) (ts : List E) (es : List Expr) : MetaM (Expr × Expr) := do
  match ts, es with
  | t :: ts, e :: es =>
    let h ← prove c ρ t e
    let (hs, vs) ← proves c ρ ts es
    let v ← mkEnc e
    return (mkAppN (mkConst ``Evs.cons) #[c.P, ρ, qE t, mkL (mkConst ``E) (ts.map qE), v, vs, h, hs],
      mkApp3 (mkConst ``List.cons [0]) (mkConst ``V) v vs)
  | _, _ => return (mkApp2 (mkConst ``Evs.nil) c.P ρ, mkApp (mkConst ``List.nil [0]) (mkConst ``V))

/-- The arguments of `fn` (captures, then the rest) at which it is the call `e`. -/
partial def callArgs (fn : Fn) (e : Expr) (_caps dyn : Array Expr) : MetaM (List Expr) := do
  let (ms, _, b) ← lambdaMetaTelescope fn.lean
  unless ← isDefEq b e do throwError "the call{indentExpr e}\nis not{indentExpr b}"
  let xs ← ms.mapM instantiateMVars
  let k := xs.size - dyn.size
  return (xs.extract 0 k ++ dyn).toList

/-- The body of `fn` at arguments `xs` evaluates to the call's value. -/
partial def proofOf (c : PCtx) (fn : Fn) (xs : List Expr) : MetaM Expr := do
  match c.thms[fn.name]? with
  | some (.inl thm) => return mkAppN thm xs.toArray
  | some (.inr ihs) =>
    let want := evT c (mkEnv (fn.params.zip (← xs.mapM mkEnc)) envNil) (qE fn.code) (← mkEnc (fn.lean.beta xs.toArray))
    for ih in ihs do
      let (ms, _, t) ← forallMetaTelescope (← inferType ih)
      if ← isDefEq t want then return ← instantiateMVars (mkAppN ih ms)
    throwError "no induction hypothesis for{indentExpr (fn.lean.beta xs.toArray)}"
  | none => throwError "{fn.name} is not proved yet"
end

/-- `∀ args, Ev P [params = enc args] code (enc (f args))` -/
def statement (c : PCtx) (fn : Fn) : MetaM Expr :=
  lambdaTelescope fn.lean fun xs app => do
    let ρ := mkEnv (fn.params.zip (← xs.toList.mapM mkEnc)) envNil
    mkForallFVars xs (evT c ρ (qE fn.code) (← mkEnc app))

/-- The body's proof at `xs`, carried from the unfolded right-hand side to the call. -/
def bodyProof (c : PCtx) (fn : Fn) (xs : Array Expr) : MetaM Expr := do
  let eqn := fn.eqn.beta xs
  let some (ty, _, rhs) := (← instantiateMVars (← inferType eqn)).eq? | unreachable!
  let ρ := mkEnv (fn.params.zip (← xs.toList.mapM mkEnc)) envNil
  let p ← prove c ρ fn.code rhs
  let motive ← withLocalDeclD `z ty fun z => do mkLambdaFVars #[z] (evT c ρ (qE fn.code) (← mkEnc z))
  mkAppOptM ``Eq.mpr #[none, none, ← mkAppM ``congrArg #[motive, eqn], p]

def proveFn (c : PCtx) (fn : Fn) : MetaM Expr := do
  unless fn.recursive do
    return ← lambdaTelescope fn.lean fun xs _ => do mkLambdaFVars xs (← bodyProof c fn xs)
  -- structural recursion: induction on each argument of an inductive type in turn, last first
  let n ← lambdaTelescope fn.lean fun xs _ => return xs.size
  let mut err := m!"no argument to do induction on"
  for j in (List.range n).reverse do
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
      unless iv.isRec do continue
      let subs ← g.induction x (mkRecName ind)
      for sub in subs, cn in iv.ctors do
        let (ys, g) ← sub.mvarId.introN (n - 1)
        g.withContext do
          let some (.ctorInfo cv) := (← getEnv).find? cn | unreachable!
          let major := mkAppN (mkAppN (mkConst cn t.getAppFn.constLevels!) t.getAppArgs)
            (sub.fields.extract 0 cv.numFields)
          let ys := ys.map mkFVar
          let args := (ys.toList.take j ++ [major] ++ ys.toList.drop j).toArray
          let ihs ← sub.fields.toList.filterM fun f => do isProp (← inferType f)
          g.assign (← bodyProof { c with thms := c.thms.insert fn.name (.inr ihs) } fn args)
      return ← instantiateMVars goal
    catch e => s.restore; err := e.toMessageData
  throwError "{fn.name}: {err}"

/-- `f` and what it calls, translated; callees first. -/
def translate (f : Name) : MetaM St := do
  let go : M Unit := do
    let t ← inferType (← mkConstWithFreshMVarLevels f)
    forallTelescope t fun xs _ => do
      let (st, caps, dyn) ← split xs
      discard <| fnFor f st caps dyn
  return (← go.run {}).2

/-- `#small f`: translate `f` and prove the translation. -/
elab "#small " id:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverloadWithInfo id
  let st ← translate f
  let base := f ++ `small
  let prog := mkL (mkApp2 (mkConst ``Prod [0, 0]) tStr tArm) <| st.fns.toList.map fun fn =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) tStr tArm (mkStrLit fn.name) (qArm fn.params (qE fn.code))
  addDecl <| .defnDecl { name := base ++ `prog, levelParams := [], type := mkConst ``Prog, value := prog
                         hints := .abbrev, safety := .safe }
  let mut c : PCtx := { P := mkConst (base ++ `prog), fns := st.fns, thms := {} }
  for fn in st.fns do
    let ty ← instantiateMVars (← statement c fn)
    let pf ← instantiateMVars (← proveFn c fn)
    let n := base ++ fn.name.toName
    addDecl <| .thmDecl { name := n, levelParams := [], type := ty, value := pf }
    c := { c with thms := c.thms.insert fn.name (.inl (mkConst n)) }
    let axs ← collectAxioms n
    logInfo m!"proved {n}\n  {ty}\n  axioms: {axs.toList}"

/-- `enc_instance T`: the encoding of a structure or a non-recursive inductive without parameters. -/
elab "enc_instance " id:ident : command => liftTermElabM do
  let t ← realizeGlobalConstNoOverloadWithInfo id
  let some (.inductInfo iv) := (← getEnv).find? t | throwError "not an inductive type"
  if iv.isRec || iv.numParams + iv.numIndices > 0 then throwError "recursive, or with parameters"
  let T := mkConst t
  let fn ← withLocalDeclD `x T fun x => do
    let alts ← iv.ctors.mapM fun cn => do
      let some (.ctorInfo cv) := (← getEnv).find? cn | unreachable!
      forallTelescope cv.type fun ys _ => do
        mkLambdaFVars ys (mkApp2 (mkConst ``V.con) (mkRawNatLit cv.cidx) (mkL (mkConst ``V) (← ys.toList.mapM fun y => (mkEnc y : MetaM Expr))))
    mkLambdaFVars #[x] (mkAppN (mkConst (mkCasesOnName t) [1])
      (#[← mkLambdaFVars #[x] (mkConst ``V), x] ++ alts.toArray))
  let n := t ++ `small ++ `enc
  addDecl <| .defnDecl { name := n, levelParams := [], type := mkApp (mkConst ``Enc) T
                         value := mkApp2 (mkConst ``Enc.mk) T fn, hints := .abbrev, safety := .safe }
  setReducibilityStatus n .reducible
  addInstance n .global 1000

end Small
