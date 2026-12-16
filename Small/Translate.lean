import Lean
import Small.Lib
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

/-- `e` beta-reduced at its head, through annotations. -/
partial def norm (e : Expr) : Expr :=
  let e := e.consumeMData
  let f := e.getAppFn
  if f.isMData then norm (mkAppN f.consumeMData e.getAppArgs)
  else if f.isLambda && e.isApp then norm e.headBeta else e

/-- From `p : m b` and `h : a = b`, `m a`. The kernel checks it. -/
def transport (ty a b motive h p : Expr) : MetaM Expr := do
  let u ← getLevel ty
  let hh := mkAppN (mkConst ``congrArg [u, .succ .zero]) #[ty, mkSort .zero, a, b, motive, h]
  return mkAppN (mkConst ``Eq.mpr [.zero]) #[motive.beta #[a], motive.beta #[b], hh, p]

partial def qV : V → Expr
  | .arr vs => mkApp (mkConst ``V.arr) (qList (mkConst ``V) (vs.map qV))
  | .int i => mkApp (mkConst ``V.int) (toExpr i)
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

/-- `natAdd`, `uAdd32`: the name its rule starts with. -/
def opName (op : Op) : String := (((toString (repr op)).splitOn ".").getLast!).replace " " ""
deriving instance ToExpr for Ty
deriving instance ToExpr for Op
def qOp (op : Op) : Expr := toExpr op

partial def qE : E → Expr
  | .var x => mkApp (mkConst ``E.var) (mkStrLit x)
  | .lit v => mkApp (mkConst ``E.lit) (qV v)
  | .let_ x e b => mkApp3 (mkConst ``E.let_) (mkStrLit x) (qE e) (qE b)
  | .con ty t es => mkApp3 (mkConst ``E.con) (mkStrLit ty) (mkRawNatLit t) (mkL (mkConst ``E) (es.map qE))
  | .field ty i e => mkApp3 (mkConst ``E.field) (mkStrLit ty) (mkRawNatLit i) (qE e)
  | .call f es => mkApp2 (mkConst ``E.call) (mkStrLit f) (mkL (mkConst ``E) (es.map qE))
  | .prim op es => mkApp2 (mkConst ``E.prim) (qOp op) (mkL (mkConst ``E) (es.map qE))
  | .case ty e arms => mkApp3 (mkConst ``E.case) (mkStrLit ty) (qE e) (mkL tArm (arms.map fun (xs, b) => qArm xs (qE b)))

/-! ## The view of a Lean term both passes share -/

inductive View where
  | nat (n : Nat) | str (s : String) | int (n : Nat)
  | let_ (n : Name) (ty v b : Expr)
  | ctor (i : Nat) (fields : List Expr)
  /-- An operation, its arguments, and its rule at them. -/
  | prim (op : Op) (args : List Expr) (rule : Expr)
  /-- `if c then x else y`; `c` is `b = true` when `eqTrue` -/
  | ite (c inst x y : Expr)
  /-- `if h : c then x h else y h` -/
  | dite (c inst x y : Expr)
  /-- `T.casesOn`: the whole application, the scrutinee's argument index, the alternatives -/
  | cases (app : Expr) (major : Nat) (ctors : List Name) (alts : List Expr)
  | proj (e : Expr) (ctor : Name) (i : Nat)
  | call (f : Name) (args : Array Expr)

def isNat (t : Expr) : MetaM Bool := return (← whnf t).isConstOf ``Nat

def isStr (t : Expr) : MetaM Bool := return (← whnf t).isConstOf ``String
def isInt (t : Expr) : MetaM Bool := return (← whnf t).isConstOf ``Int
def uWidth? (t : Expr) : MetaM (Option Nat) := return match (← whnf t).constName? with
  | some ``UInt8 => some 8 | some ``UInt16 => some 16 | some ``UInt32 => some 32 | some ``UInt64 => some 64
  | _ => none

/-- Types with a value that is represented by the host's null: `Option`, `List`. -/
def nullable (t : Expr) : MetaM Bool := do
  let t ← whnf t
  return t.isAppOf ``Option || t.isAppOf ``List || t.isAppOf ``Map

/-- The type as the core and its printers name it; a type with constructors is named with its arguments. -/
partial def tyOf (t : Expr) : MetaM Ty := do
  let t ← whnf t
  let .const c _ := t.getAppFn | throwError "no name for the type{indentExpr t}"
  match c with
  | ``Nat => return .nat | ``Int => return .int | ``String => return .str | ``Char => return .char
  | ``UInt8 => return .u 8 | ``UInt16 => return .u 16 | ``UInt32 => return .u 32 | ``UInt64 => return .u 64
  | ``Array => return .arr (← tyOf t.appArg!)
  | _ =>
    let n := match c with
      | ``List => "List" | ``Option => "Option" | ``Prod => "Pair" | ``Map => "Map" | ``Bool => "Bool" | _ => toString c
    let as ← t.getAppArgs.toList.mapM fun a => return (← tyOf a).key
    return .data (if as.isEmpty then n else s!"{n}<{", ".intercalate as}>")

/-- The Lean functions that are operations. -/
def op? (c : Name) (args : Array Expr) : MetaM (Option (Op × List Expr)) := do
  let bin (n i : Option Op) (u : Option (Nat → Op)) (s : Option Op := none) : MetaM (Option (Op × List Expr)) := do
    let #[t, t', _, _, a, b] := args | return none
    unless ← isDefEq t t' do return none
    let op ← if ← isNat t then pure n else if ← isInt t then pure i else if ← isStr t then pure s
      else pure <| (← uWidth? t).bind fun w => u.map (· w)
    return op.map (·, [a, b])
  let w? : Option Nat := match c.getPrefix with
    | ``UInt8 => some 8 | ``UInt16 => some 16 | ``UInt32 => some 32 | ``UInt64 => some 64 | _ => none
  if let some w := w? then
    match c.getString! with
    | "toNat" => return some (.uToNat w, args.toList)
    | "ofNat" => return some (.uOfNat w, args.toList)
    | _ => pure ()
  match c with
  | ``HAdd.hAdd => bin (some .natAdd) (some .intAdd) (some .uAdd)
  | ``HSub.hSub => bin (some .natSub) (some .intSub) (some .uSub)
  | ``HMul.hMul => bin (some .natMul) (some .intMul) (some .uMul)
  | ``HDiv.hDiv => bin (some .natDiv) (some .intDiv) none
  | ``HMod.hMod => bin (some .natMod) (some .intMod) none
  | ``HXor.hXor => bin none none (some .uXor)
  | ``HShiftRight.hShiftRight => bin none none (some .uShr)
  | ``HAppend.hAppend => bin none none none (some .strAppend)
  | ``Int.ofNat => return some (.intOfNat, args.toList)
  | ``Int.toNat => return some (.intToNat, args.toList)
  | ``Nat.repr => return some (.natRepr, args.toList)
  | ``String.toList => return some (.strChars, args.toList)
  | ``String.ofList => return some (.strOfChars, args.toList)
  | ``Char.toNat => return some (.charToNat, args.toList)
  | ``Char.ofNat => return some (.charOfNat, args.toList)
  | _ => return none

/-- A `match` with an "all other cases" arm is `T._sparseCasesOn`, whose last alternative takes a
proof that no other one matched. Rewritten to `T.casesOn` with that arm repeated; with the proof
that the two are equal (each case by `rfl`). -/
def unsparse? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let .const c ls := e.getAppFn | return none
  unless c.getString!.startsWith "_sparseCasesOn" do return none
  let args := e.getAppArgs
  let T ← lambdaTelescope ((← getConstInfoDefn c).value) fun _ b => return b.getAppFn.constName!.getPrefix
  let some (.inductInfo iv) := (← getEnv).find? T | return none
  let m := iv.numParams + 1
  unless args.size == (← getConstInfoDefn c).type.getNumHeadForalls && iv.numIndices == 0 do return none
  let β ← lambdaTelescope args[iv.numParams]! fun ys b => do
    let b ← Core.betaReduce b
    if ys.any fun y => b.containsFVar y.fvarId! then throwError "a match whose type depends on its value"
    return b
  let .lam _ _ dflt _ := norm args.back! | throwError "unexpected alternative{indentExpr args.back!}"
  if dflt.hasLooseBVars then throwError "an arm uses the proof that the others don't match"
  let at_ (y : Expr) : MetaM Expr := do
    let f := mkAppN e.getAppFn ((args.set! m y).pop)
    let .forallE _ d _ _ ← whnf (← inferType f) | throwError "sparse casesOn {c}"
    let .forallE _ p _ _ ← whnf d | throwError "sparse casesOn {c}"
    return mkApp f (.lam `h p dflt .default)
  let xT ← inferType args[m]!
  let alts ← iv.ctors.toArray.mapM fun cn => do
    let some (.ctorInfo cv) := (← getEnv).find? cn | unreachable!
    forallBoundedTelescope (← instantiateForall cv.type (args.extract 0 iv.numParams)) cv.numFields fun ys _ => do
      let y := mkAppN (mkConst cn xT.getAppFn.constLevels!) (xT.getAppArgs ++ ys)
      -- the arm this constructor reaches
      let some r ← delta? (← at_ y) | throwError "sparse casesOn {c}"
      let r := r.headBeta
      let some r' ← reduceRecMatcher? r | throwError "sparse casesOn {c}:{indentExpr r}"
      mkLambdaFVars ys (norm r')
  let u ← getLevel β
  let cases (y : Expr) : Expr := mkAppN (mkConst (mkCasesOnName T) (u :: xT.getAppFn.constLevels!))
    (args.extract 0 iv.numParams ++ #[.lam `x xT β .default, y] ++ alts)
  let motive ← withLocalDeclD `y xT fun y => do mkLambdaFVars #[y] (← mkEq (← at_ y) (cases y))
  let rfls ← iv.ctors.toArray.mapM fun cn => do
    let some (.ctorInfo cv) := (← getEnv).find? cn | unreachable!
    forallBoundedTelescope (← instantiateForall cv.type (args.extract 0 iv.numParams)) cv.numFields fun ys _ => do
      let y := mkAppN (mkConst cn xT.getAppFn.constLevels!) (xT.getAppArgs ++ ys)
      mkLambdaFVars ys (← mkEqRefl (cases y))
  let pf := mkAppN (mkConst (mkCasesOnName T) (.zero :: xT.getAppFn.constLevels!))
    (args.extract 0 iv.numParams ++ #[motive, args[m]!] ++ rfls)
  let _ := ls
  return some (cases args[m]!, pf)

/-- `e` with its `match` unfolded as far as a sparse one. -/
partial def toSparse? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e := norm e
  let .const c _ := e.getAppFn | return none
  if (← getMatcherInfo? c).isSome then
    let some e' ← delta? e | return none
    return ← toSparse? (norm e')
  unsparse? e

def primAt (op : Op) (as : List Expr) (inst : Option Expr) : View :=
  .prim op as (mkAppN (mkConst (`Small.Op ++ (opName op ++ "_ok").toName)) (as.toArray ++ inst.toArray))

/-- Array operations: their rules take the element type and its encoding too. -/
def arrOp? (c : Name) (args : Array Expr) : MetaM (Option View) := do
  let mk (op : Op) (as : List Expr) (rule : Name) (ra : Array Expr) : MetaM (Option View) :=
    return some (.prim op as (← mkAppM rule ra))
  match c, args with
  | ``Array.size, #[_, xs] => mk .arrSize [xs] ``Op.arrSize_ok #[xs]
  | ``Array.push, #[_, xs, x] => mk .arrPush [xs, x] ``Op.arrPush_ok #[xs, x]
  | ``Array.set, #[_, xs, i, x, h] => mk .arrSet [xs, i, x] ``Op.arrSet_ok #[xs, i, x, h]
  | ``GetElem.getElem, #[coll, idx, _, _, _, xs, i, h] =>
    if (← whnf coll).isAppOf ``Array && (← isNat idx) then mk .arrGet [xs, i] ``Op.arrGet_ok #[xs, i, h]
    else return none
  | ``Array.getInternal, #[_, xs, i, h] => mk .arrGet [xs, i] ``Op.arrGet_ok #[xs, i, h]
  | ``Array.toList, #[_, xs] => mk .arrToList [xs] ``Op.arrToList_ok #[xs]
  | ``List.toArray, #[_, xs] => mk .arrOfList [xs] ``Op.arrOfList_ok #[xs]
  | ``Array.mk, #[_, xs] => mk .arrOfList [xs] ``Op.arrOfList_ok #[xs]
  | ``Array.empty, #[t] | ``Array.mkEmpty, #[t, _] =>
    let ty ← tyOf t
    return some (.prim (.arrEmpty ty) [] (← mkAppOptM ``Op.arrEmpty_ok #[some t, none, some (toExpr ty)]))
  | _, _ => return none

partial def view (e : Expr) : MetaM View := do
  let e := norm e
  match e with
  | .lit (.natVal n) => return .nat n
  | .lit (.strVal s) => return .str s
  | .letE n ty v b _ => return .let_ n ty v b
  | .proj t i x =>
    if t == ``Array then return ← view (mkApp2 (mkConst ``Array.toList [0]) (← inferType x).appArg! x)
    let some (.inductInfo iv) := (← getEnv).find? t | throwError "projection of {t}"
    return .proj x iv.ctors.head! i
  | _ =>
  let .const c _ := e.getAppFn | throwError "no rule for{indentExpr e}"
  if let some (e', _) ← toSparse? e then return ← view e'
  let args := e.getAppArgs
  let env ← getEnv
  match c, args with
  | ``OfNat.ofNat, #[t, .lit (.natVal n), _] =>
    if ← isNat t then return .nat n
    if ← isInt t then return .int n
  | ``ite, #[_, p, inst, x, y] => return .ite p inst x y
  | ``dite, #[_, p, inst, x, y] => return .dite p inst x y
  | ``Decidable.decide, #[p, inst] =>
    let cmp (t : Expr) (n i : Op) (s : Option Op) (a b : Expr) : MetaM (Option View) := do
      if ← isNat t then return some (primAt n [a, b] inst)
      if ← isInt t then return some (primAt i [a, b] inst)
      if ← isStr t then return s.map (primAt · [a, b] inst)
      return none
    let v? ← match p.getAppFnArgs with
      | (``LT.lt, #[t, _, a, b]) => cmp t .natLt .intLt (some .strLt) a b
      | (``LE.le, #[t, _, a, b]) => cmp t .natLe .intLe none a b
      | (``GT.gt, #[t, _, a, b]) => cmp t .natLt .intLt (some .strLt) b a
      | (``GE.ge, #[t, _, a, b]) => cmp t .natLe .intLe none b a
      | (``Eq, #[t, a, b]) => cmp t .natEq .intEq (some .strEq) a b
      | _ => pure none
    if let some v := v? then return v
    throwError "no rule for the condition{indentExpr p}"
  | _, _ => pure ()
  if let some v ← arrOp? c args then return v
  if let some (op, as) ← op? c args then return primAt op as none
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
    return ← view (norm e')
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
  /-- the parameters' types and the result's -/
  sig : List Ty × Ty
  code : E
  recursive : Bool
  deriving Inhabited

/-- A type with constructors that the code mentions, for printers. -/
structure TyInfo where
  label : String
  lean : Expr
  ctors : List (String × List (String × Ty))
  deriving Inhabited

structure St where
  fns : Array Fn := #[]
  /-- being translated: Lean function, static arguments, name, captures -/
  stack : List (Name × Array (Option Expr) × String × Array Expr) := []
  recs : NameSet := {}
  /-- the function names taken, and the variable names taken in the function being translated -/
  taken : NameSet := {}
  vars : NameSet := {}
  /-- the translated function of a Lean function without static arguments -/
  plain : NameMap String := {}
  /-- the translated functions without captures: Lean function, static arguments, name -/
  shared : List (Name × Array (Option Expr) × String) := []
  types : Array TyInfo := #[]

abbrev M := StateRefT St MetaM
abbrev Ctx := List (Expr × String)

/-- `base`, or `base2`, … when it is taken. -/
partial def free (taken : NameSet) (base : String) (k : Nat := 1) : String :=
  let n := if k == 1 then base else s!"{base}{k}"
  if taken.contains n.toName then free taken base (k + 1) else n

def clean (n : Name) : String :=
  let s := match n.eraseMacroScopes with | .str _ t => t | _ => "x"
  let s := String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')
  let s := if s == "" || s.front.isDigit then "x" ++ s else s
  -- words some target language reserves
  if s ∈ ["default", "new", "var", "let", "const", "class", "function", "return", "switch", "case", "in", "type",
      "range", "func", "map", "for", "if", "else", "while", "do", "this", "null", "true", "false", "enum"] then s ++ "_" else s

def fresh (n : Name) : M String := do
  let x := free (← get).vars (clean n)
  modify fun s => { s with vars := s.vars.insert x.toName }
  return x

/-- A function's own name: after its type's, when it belongs to one. -/
def own (env : Environment) (lower : String → String) (f : Name) : String :=
  match f with
  | .str p@(.str _ t) n =>
    if env.find? p matches some (.inductInfo _) then s!"{t}_{clean n.toName}"
    else if t.startsWith "instBEq" then s!"{t.drop 7}_{clean n.toName}"
    else if t.startsWith "inst" then s!"{lower (t.drop 4).toString}_{clean n.toName}"
    else clean n.toName
  | _ => clean f

def freshFn (f : Name) (outer : List String) : M String := do
  let env ← getEnv
  let lower (t : String) : String := match t.toList with | c :: cs => String.ofList (c.toLower :: cs) | [] => t
  let base := match f, outer with
    -- library code is named after the function that uses it
    | .str _ n, o :: _ => if f.getRoot ∈ [`List, `Array, `Option, `Nat] || f.getPrefix == `Small.Loop then s!"{o}_{clean n.toName}" else own env lower f
    | _, _ => own env lower f
  let x := free (← get).taken base
  modify fun s => { s with taken := s.taken.insert x.toName }
  return x

/-- Record `t`, and the types its values are made of. -/
partial def regTy (t : Expr) : M Unit := do
  let t ← whnf t
  let .const c _ := t.getAppFn | return
  if c == ``Array then return ← regTy t.appArg!
  let .data l ← tyOf t | return
  if l == "Bool" || (← get).types.any (·.label == l) then return
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "not a type with constructors{indentExpr t}"
  modify fun s => { s with types := s.types.push { label := l, lean := t, ctors := [] } }
  let ctors ← iv.ctors.mapM fun cn => do
    let ct ← instantiateForall (← inferType (mkConst cn t.getAppFn.constLevels!)) (t.getAppArgs.extract 0 iv.numParams)
    forallTelescope ct fun ys _ => do
      let mut fs := []
      for y in ys do
        let n := clean (← y.fvarId!.getUserName)
        let n := free (fs.foldl (fun (s : NameSet) (p : String × Ty) => s.insert p.1.toName) (NameSet.empty.insert `tag)) n
        let yt ← inferType y
        regTy yt
        fs := fs ++ [(n, ← tyOf yt)]
      return (cn.getString!, fs)
  modify fun s => { s with types := s.types.map fun ti => if ti.label == l then { ti with ctors } else ti }

def label (t : Expr) : M String := do
  regTy t
  match ← tyOf t with
  | .data l => return l
  | _ => throwError "a type without constructors{indentExpr t}"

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
  let e := norm (← instantiateMVars e)
  if let some (_, x) := ρ.find? (·.1 == e) then return .var x
  regTy (← inferType e)
  match ← view e with
  | .nat n => return .lit (.nat n)
  | .str s => return .lit (.str s)
  | .int n => return .lit (.int n)
  | .let_ n ty v b =>
    let v' ← gen ρ v
    let x ← fresh n
    withLocalDeclD n ty fun y => return .let_ x v' (← gen ((y, x) :: ρ) (b.instantiate1 y))
  | .ctor i fs => return .con (← label (← inferType e)) i (← fs.mapM (gen ρ))
  | .prim op as _ => return .prim op (← as.mapM (gen ρ))
  | .ite c inst x y => return .case "Bool" (← genCond ρ c inst) [([], ← gen ρ y), ([], ← gen ρ x)]
  | .dite c inst x y =>
    let under (p f : Expr) : M E := withLocalDeclD `h p fun h => gen ρ (f.beta #[h])
    return .case "Bool" (← genCond ρ c inst) [([], ← under (mkNot c) y), ([], ← under c x)]
  | .cases app m ctors alts =>
    let s ← gen ρ app.getAppArgs[m]!
    let arms ← (ctors.zip alts).mapM fun (c, alt) => do
      let some (.ctorInfo cv) := (← getEnv).find? c | unreachable!
      forallBoundedTelescope (← inferType alt) cv.numFields fun ys _ => do
        let xs ← ys.toList.mapM fun y => do fresh (← y.fvarId!.getUserName)
        return (xs, ← gen (ys.toList.zip xs ++ ρ) (alt.beta ys))
    return .case (← label (← inferType app.getAppArgs[m]!)) s arms
  | .proj x _ i => return .field (← label (← inferType x)) i (← gen ρ x)
  | .call f args =>
    let (st, caps, dyn) ← split args
    let g ← fnFor f st caps dyn
    return .call g ((← caps.toList.mapM (gen ρ)) ++ (← dyn.toList.mapM (gen ρ)))

/-- A condition, as the Bool it decides. -/
partial def genCond (ρ : Ctx) (c inst : Expr) : M E := do
  if let some (_, b, t) := c.eq? then if t.isConstOf ``Bool.true then return ← gen ρ b
  gen ρ (mkApp2 (mkConst ``Decidable.decide) c inst)

/-- The core function of `f` at static arguments `st`, translating it if it is new. -/
partial def fnFor (f : Name) (st : Array (Option Expr)) (caps dyn : Array Expr) : M String := do
  for (f', st', g, _) in (← get).stack do
    if f == f' then
      if ← sameStatic st st' then
        modify fun s => { s with recs := s.recs.insert g.toName }
        return g
  let eqn ← match loopEqn.lookup f with
    | some thm => pure thm
    | none => match ← getUnfoldEqnFor? f (nonRec := true) with
      | some thm => pure thm
      | none => throwError "no unfolding theorem for {f}"
  -- abstract the captures and the dynamic arguments
  let tys ← dyn.mapM fun a => do instantiateMVars (← inferType a)
  let fnTy ← inferType (← mkConstWithFreshMVarLevels f)
  let names ← forallTelescope fnTy fun xs _ => xs.mapM (·.fvarId!.getUserName)
  let dynNames := (Array.range st.size).filter (fun i => st[i]!.isNone) |>.map fun i => names[i]!
  let isPlain := caps.isEmpty && st.all Option.isNone
  let closed := caps.isEmpty && st.all fun a => a.all fun a => !a.hasFVar && !a.hasMVar
  if closed then
    for (f', st', g) in (← get).shared do
      if f == f' then if ← sameStatic st st' then return g
  -- a library function without a function argument is shared, so it isn't named after its first user
  let noFun ← st.allM fun a => do match a with
    | some a => return !(← whnf (← inferType a)).isForall
    | none => return true
  let outer := (← get).stack.map (·.2.2.1)
  let g ← freshFn f (if closed && noFun then [] else outer)
  if closed then modify fun s => { s with shared := (f, st, g) :: s.shared }
  if isPlain then modify fun s => { s with plain := s.plain.insert f g }
  let outerVars := (← get).vars
  modify fun s => { s with vars := {} }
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
    for y in caps ++ ys do regTy (← inferType y)
    regTy (← inferType app)
    let sig := (← (caps ++ ys).toList.mapM fun x => do tyOf (← inferType x), ← tyOf (← inferType app))
    let fn : Fn := {
      name := g, lean := ← mkLambdaFVars (caps ++ ys) app, eqn := ← mkLambdaFVars (caps ++ ys) thm
      params := (capNames ++ yNames).toList, sig, code, recursive := (← get).recs.contains g.toName }
    modify fun s => { s with fns := s.fns.push fn, vars := outerVars }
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
def mkCase (c : PCtx) (ty : String) (ρ s : Expr) (t : Nat) (vs : List Expr) (arms : List (List String × E)) (v hs hb : Expr) : Expr :=
  let (xs, b) := arms[t]!
  mkAppN (mkConst ``Ev.case) #[c.P, ρ, mkStrLit ty, s, mkRawNatLit t, mkL (mkConst ``V) vs,
    mkL tArm (arms.map fun (xs, b) => qArm xs (qE b)), qNames xs, qE b, v, hs,
    rflOf (mkApp (mkConst ``Option [0]) tArm) (mkApp2 (mkConst ``Option.some [0]) tArm (qArm xs (qE b))),
    natRfl xs.length, hb]

mutual
/-- A proof of `Ev P ρ ⌜t⌝ (enc e)`. -/
partial def prove (c : PCtx) (ρ : Expr) (t : E) (e : Expr) : MetaM Expr := do
  let e := norm (← instantiateMVars e)
  let ve ← mkEnc e
  match t with
  | .var x => return mkAppN (mkConst ``Ev.var) #[c.P, ρ, mkStrLit x, ve,
      rflOf (mkApp (mkConst ``Option [0]) (mkConst ``V)) (mkApp2 (mkConst ``Option.some [0]) (mkConst ``V) ve)]
  | .lit v => return mkApp3 (mkConst ``Ev.lit) c.P ρ (qV v)
  | _ =>
  if let some (e', h) ← toSparse? e then
    -- `h : e = e'`
    let p ← prove c ρ t e'
    let motive ← withLocalDeclD `z (← inferType e) fun z => do mkLambdaFVars #[z] (evT c ρ (qE t) (← mkEnc z))
    return ← transport (← inferType e) e e' motive h p
  match t, ← view e with
  | .let_ x tv tb, .let_ _ ty v b =>
    let hv ← prove c ρ tv v
    let hb ← withLocalDeclD `y ty fun y => do
      mkLambdaFVars #[y] (← prove c (envCons x (← mkEnc y) ρ) tb (b.instantiate1 y))
    return mkAppN (mkConst ``Ev.let_) #[c.P, ρ, mkStrLit x, qE tv, qE tb, ← mkEnc v, ve, hv, mkApp hb v]
  | .con ty i ts, .ctor _ fs =>
    let (hs, vs) ← proves c ρ ts fs
    return mkAppN (mkConst ``Ev.con) #[c.P, ρ, mkStrLit ty, mkRawNatLit i, mkL (mkConst ``E) (ts.map qE), vs, hs]
  | .prim op ts, .prim _ xs ok =>
    let (hs, vs) ← proves c ρ ts xs
    return mkAppN (mkConst ``Ev.prim) #[c.P, ρ, qOp op, mkL (mkConst ``E) (ts.map qE), vs, ve, hs, ok]
  | .case _ s [(_, t0), (_, t1)], .ite p inst x y =>
    let hs ← proveCond c ρ s p inst
    let ty ← inferType e
    let i ← synthInstance (← mkAppM ``Enc #[ty])
    return mkAppN (mkConst ``Ev.ite) #[c.P, ρ, qE s, qE t0, qE t1, ty, i, p, inst, x, y, hs,
      ← prove c ρ t1 x, ← prove c ρ t0 y]
  | .case _ s [(_, t0), (_, t1)], .dite p inst x y =>
    let hs ← proveCond c ρ s p inst
    let ty ← inferType e
    let i ← synthInstance (← mkAppM ``Enc #[ty])
    let under (q : Expr) (t : E) (f : Expr) : MetaM Expr :=
      withLocalDeclD `h q fun h => do mkLambdaFVars #[h] (← prove c ρ t (f.beta #[h]))
    return mkAppN (mkConst ``Ev.dite) #[c.P, ρ, qE s, qE t0, qE t1, ty, i, p, inst, x, y, hs,
      ← under p t1 x, ← under (mkNot p) t0 y]
  | .field ty j s, .proj x cn i =>
    let some (.ctorInfo cv) := (← getEnv).find? cn | unreachable!
    let .const ind _ := (← whnf (← inferType x)).getAppFn | unreachable!
    let vs ← (List.range cv.numFields).mapM fun j => mkEnc (mkProj ind j x)
    let hs ← prove c ρ s x
    return mkAppN (mkConst ``Ev.field) #[c.P, ρ, mkStrLit ty, mkRawNatLit j, qE s, mkRawNatLit 0, mkL (mkConst ``V) vs, ve, hs,
      rflOf (mkApp (mkConst ``Option [0]) (mkConst ``V)) (mkApp2 (mkConst ``Option.some [0]) (mkConst ``V) vs[i]!)]
  | .case ty s arms, .cases app m ctors alts =>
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
        return mkCase c ty ρ (qE s) cv.cidx vs arms ve hs hb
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
          mkLambdaFVars (ys.push h) (mkCase c ty ρ (qE s) cv.cidx vs arms v h hb)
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

partial def proveCond (c : PCtx) (ρ : Expr) (s : E) (p inst : Expr) : MetaM Expr := do
  if let some (_, b, tt) := p.eq? then
    if tt.isConstOf ``Bool.true then
      return mkAppN (mkConst ``Ev.eqTrue) #[c.P, ρ, qE s, b, inst, ← prove c ρ s b]
  prove c ρ s (mkApp2 (mkConst ``Decidable.decide) p inst)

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
  let some (ty, lhs, rhs) := (← instantiateMVars (← inferType eqn)).eq? | unreachable!
  let ρ := mkEnv (fn.params.zip (← xs.toList.mapM mkEnc)) envNil
  let p ← prove c ρ fn.code rhs
  let motive ← withLocalDeclD `z ty fun z => do mkLambdaFVars #[z] (evT c ρ (qE fn.code) (← mkEnc z))
  transport ty lhs rhs motive eqn p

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

/-- `fs` and what they call, translated; callees first. -/
def translateAll (fs : List Name) : MetaM St := do
  let go : M Unit := fs.forM fun f => do
    let t ← inferType (← mkConstWithFreshMVarLevels f)
    forallTelescope t fun xs _ => do
      let (st, caps, dyn) ← split xs
      discard <| fnFor f st caps dyn
  return (← go.run {}).2

def translate (f : Name) : MetaM St := translateAll [f]

/-- The program as a constant, and each function's theorem. -/
def proveAll (base : Name) (st : St) (log : Bool) : MetaM Unit := do
  let prog := mkL (mkApp2 (mkConst ``Prod [0, 0]) tStr tArm) <| st.fns.toList.map fun fn =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) tStr tArm (mkStrLit fn.name) (qArm fn.params (qE fn.code))
  addDecl <| .defnDecl { name := base ++ `prog, levelParams := [], type := mkConst ``Prog, value := prog
                         hints := .abbrev, safety := .safe }
  let mut c : PCtx := { P := mkConst (base ++ `prog), fns := st.fns, thms := {} }
  for fn in st.fns do
    let ty ← instantiateMVars (← statement c fn)
    let pf ← instantiateMVars (← proveFn c fn)
    let n := base ++ fn.name.toName
    -- checked now, so that nothing is reported proved before the kernel has accepted it
    withOptions (Elab.async.set · false) do
      addDecl <| .thmDecl { name := n, levelParams := [], type := ty, value := pf }
    c := { c with thms := c.thms.insert fn.name (.inl (mkConst n)) }
    let axs ← collectAxioms n
    if let some a := axs.find? (![``propext, ``Classical.choice, ``Quot.sound].contains ·) then
      throwError "{n} depends on {a}"
    if log then logInfo m!"proved {n}\n  {ty}\n  axioms: {axs.toList}"

/-- `#small f`: translate `f` and prove the translation. -/
elab "#small " id:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverloadWithInfo id
  proveAll (f ++ `small) (← translate f) true

/-- `enc_instance T`: the encoding of a structure or a non-recursive inductive without parameters. -/
def encInstance (t : Name) : MetaM Unit := do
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

elab "enc_instance " id:ident : command => liftTermElabM do encInstance (← realizeGlobalConstNoOverloadWithInfo id)

/-- The encodings of the types of `t` that have none, inner types first. -/
partial def ensureEnc (t : Expr) : MetaM Unit := do
  let t ← whnf t
  for a in t.getAppArgs do ensureEnc a
  if (← synthInstance? (mkApp (mkConst ``Enc) t)).isSome then return
  let .const c _ := t | throwError "no encoding for{indentExpr t}"
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "no encoding for{indentExpr t}"
  for cn in iv.ctors do
    forallTelescope (← inferType (mkConst cn)) fun ys _ => do
      for y in ys do
        let yt ← inferType y
        if yt.isConstOf c then throwError "a recursive type of your own is not supported yet: {c}"
        ensureEnc yt
  encInstance c

end Small
