import Leanto.Attr
import Leanto.Core.Kernel
import Leanto.Frontend.HostTwin
import Leanto.Frontend.Terms
import Leanto.Frontend.Quote
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-! What a Lean term is to the core (`View`): `gen` and `prove` both go by `view`, so that they can't take one term for two things. -/
namespace Leanto.Frontend
open Leanto.Core
open Lean Meta Elab Command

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
  /-- a call of a parameter that holds a function the host passed in, on all its arguments -/
  | host (f : Expr) (args : Array Expr)

def isNat (t : Expr) : MetaM Bool := return (← whnf t).isConstOf ``Nat

def isStr (t : Expr) : MetaM Bool := return (← whnf t).isConstOf ``String
def isInt (t : Expr) : MetaM Bool := return (← whnf t).isConstOf ``Int
def uWidth? (t : Expr) : MetaM (Option Nat) := return match (← whnf t).constName? with
  | some ``UInt8 => some 8 | some ``UInt16 => some 16 | some ``UInt32 => some 32 | some ``UInt64 => some 64
  | _ => none

/-- Which of a constructor's fields are data: the others are proofs, and the code has none. -/
def dataFields (cn : Name) : MetaM (Array Bool) := do
  let some (.ctorInfo cv) := (← getEnv).find? cn | throwError "{cn} is not a constructor"
  forallTelescope cv.type fun xs _ => (xs.extract cv.numParams xs.size).mapM fun x => do
    return !(← isProp (← inferType x))

/-- Of the fields `xs` of `cn`, those that are data. -/
def dataOf {α} (cn : Name) (xs : List α) : MetaM (List α) := do
  return (xs.zip (← dataFields cn).toList).filterMap fun (x, d) => if d then some x else none

/-- A type's arguments that are types: a type can also take an instance (`Set α` takes an order). -/
def typeArgs (t : Expr) : MetaM (List Expr) := t.getAppArgs.toList.filterM fun a => do
  return (← whnf (← inferType a)).isSort

/-- Types with a value that is represented by the host's null: `Option`, `List`. -/
def nullable (t : Expr) : MetaM Bool := do
  let t ← whnf t
  return t.isAppOf ``Option || t.isAppOf ``List || t.isAppOf ``Map

/-- The type as the core and its printers name it; a type with constructors is named with its arguments. -/
partial def tyOf (t : Expr) : MetaM Ty := do
  let t ← whnf t
  if let .forallE _ a b _ := t then
    if b.hasLooseBVars || (← isProp a) then
      throwError "a function type that depends on its argument isn't supported as a callback{indentExpr t}"
    let a' ← tyOf a
    if a'.isFn then throwError "a callback takes values, not functions: `{t}` is higher-order"
    let r ← tyOf b
    if (Ty.fn a' r).uncurry.1.length > 2 then throwError "a callback takes one or two arguments: `{t}` takes more"
    -- what crosses the boundary with no conversion: numbers, characters, strings, booleans. A list, an array,
    -- a map, a set or a type with a host twin is converted at the edge, and that is not done for a callback
    let plain : Ty → Bool
      | .nat | .int | .u _ | .str | .char => true
      | .data l => l == "Bool"
      | _ => false
    let (as, res) := (Ty.fn a' r).uncurry
    for x in as ++ [res] do
      unless plain x do
        throwError "a callback's arguments and result must be numbers, characters, strings or booleans: `{t}` has a value of another type, which would need converting at the boundary, and that is not supported for a callback"
    return .fn a' r
  let .const c _ := t.getAppFn | throwError "no name for the type{indentExpr t}"
  match c with
  | ``Subtype => if t.hasFVar then throwError "a type that depends on a value isn't supported:{indentExpr t}\n(`xs.attach` makes one: in a `fold` or a `map`, use `xs` itself; for a recursion through a list, write the function for the list beside it, in a `mutual` block)" else return .data (toString c ++ "<" ++ ", ".intercalate (← (← typeArgs t).mapM fun a => return (← tyOf a).key) ++ ">")
  | ``Float => throwError "Float is not supported (no exact host twin): use Nat or Int (for money, integer cents)"
  | ``Nat => return .nat | ``Int => return .int | ``String => return .str | ``Char => return .char
  | ``UInt8 => return .u 8 | ``UInt16 => return .u 16 | ``UInt32 => return .u 32 | ``UInt64 => return .u 64
  | ``Array => return .arr (← tyOf t.appArg!)
  | ``Std.HashMap | ``Std.DHashMap | ``Std.TreeMap | ``Std.DTreeMap | ``Std.ExtHashMap =>
    throwError "Std.HashMap isn't supported (its order depends on hashing): use Leanto.Map, which every language has and whose order is the keys'"
  | ``Std.HashSet | ``Std.TreeSet | ``Std.ExtHashSet =>
    throwError "Std.HashSet isn't supported (its order depends on hashing): use Leanto.Set, which every language has and whose order is the keys'"
  | _ =>
    -- the names that leanto has for Lean's own types: a type of the user's with one would be taken for it
    if c == `Pair || c == `Map then
      throwError "`{c}` is the name that leanto has for {if c == `Pair then "Lean's `α × β`" else "`Leanto.Map`"}, so a type of yours can't have it outside of a namespace: put it in one, or rename it"
    let n := match c with
      | ``List => "List" | ``Option => "Option" | ``Prod => "Pair" | ``Map => "Map" | ``Bool => "Bool" | _ => toString c
    let as ← (← typeArgs t).mapM fun a => return (← tyOf a).key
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
  let xT ← whnf (← inferType args[m]!)
  let alts ← iv.ctors.toArray.mapM fun cn => do
    let some (.ctorInfo cv) := (← getEnv).find? cn | unreachable!
    forallBoundedTelescope (← instantiateForall (cv.instantiateTypeLevelParams xT.getAppFn.constLevels!) (args.extract 0 iv.numParams)) cv.numFields fun ys _ => do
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
    forallBoundedTelescope (← instantiateForall (cv.instantiateTypeLevelParams xT.getAppFn.constLevels!) (args.extract 0 iv.numParams)) cv.numFields fun ys _ => do
      let y := mkAppN (mkConst cn xT.getAppFn.constLevels!) (xT.getAppArgs ++ ys)
      mkLambdaFVars ys (← mkEqRefl (cases y))
  let pf := mkAppN (mkConst (mkCasesOnName T) (.zero :: xT.getAppFn.constLevels!))
    (args.extract 0 iv.numParams ++ #[motive, args[m]!] ++ rfls)
  let _ := ls
  return some (cases args[m]!, pf)

/-- A structure of functions, like a `Workflow`. -/
def holdsFunctions (t : Expr) : MetaM Bool := do
  let .const c us := t.getAppFn | return false
  unless isStructure (← getEnv) c && !(← isProp t) do return false
  let some (.ctorInfo cv) := (← getEnv).find? (getStructureCtor (← getEnv) c).name | return false
  forallTelescope (← instantiateForall (cv.instantiateTypeLevelParams us) t.getAppArgs) fun ys _ => do
    let ds ← dataOf cv.name ys.toList
    return !ds.isEmpty && (← ds.allM fun y => return (← whnf (← inferType y)).isForall)

def primAt (op : Op) (as : List Expr) (inst : Option Expr) : View :=
  .prim op as (mkAppN (mkConst (`Leanto.Core.Op ++ (opName op ++ "_ok").toName)) (as.toArray ++ inst.toArray))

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
  | ``List.reverseAux, #[_, xs, ys] => mk .listRevAppend [xs, ys] ``Op.listRevAppend_ok #[xs, ys]
  | ``Array.append, #[_, xs, ys] => mk .arrAppend [xs, ys] ``Op.arrAppend_ok #[xs, ys]
  | ``Array.extract, #[_, xs, a, b] => mk .arrSlice [xs, a, b] ``Op.arrSlice_ok #[xs, a, b]
  | ``Array.toList, #[_, xs] => mk .arrToList [xs] ``Op.arrToList_ok #[xs]
  -- (`#[]`)
  | ``List.toArray, #[t, xs] | ``Array.mk, #[t, xs] =>
    if xs.consumeMData.isAppOf ``List.nil then
      return some (.prim (.arrEmpty (← tyOf t)) [] (← mkAppOptM ``Op.arrEmpty_ok #[some t, none, some (toExpr (← tyOf t))]))
    mk .arrOfList [xs] ``Op.arrOfList_ok #[xs]
  | ``Array.empty, #[t] | ``Array.mkEmpty, #[t, _] =>
    let ty ← tyOf t
    return some (.prim (.arrEmpty ty) [] (← mkAppOptM ``Op.arrEmpty_ok #[some t, none, some (toExpr ty)]))
  | _, _ => return none

/-- The types whose recursion goes together with `T`'s: those of its block, and those that have them inside, as `List T` in a field. -/
def recTypes (T : Expr) : MetaM (Array Expr) := do
  let .const t us := T.getAppFn | return #[]
  let some (.recInfo rv) := (← getEnv).find? (mkRecName t) | return #[]
  let ty ← instantiateForall (rv.type.instantiateLevelParams rv.levelParams (1 :: us)) T.getAppArgs
  forallBoundedTelescope ty rv.numMotives fun ms _ => ms.mapM fun m => do
    let .forallE _ x _ _ ← inferType m | throwError "no type with constructors{indentExpr T}"
    whnf x
/-- Which of `types` the type `t` is. (Lean writes the levels in a type of a recursion as they come.) -/
def oneOf? (types : Array Expr) (t : Expr) : MetaM (Option Nat) := do
  let t ← whnf t
  for X in types, i in [0:types.size] do
    if X.getAppFn.constName? == t.getAppFn.constName? then if ← withReducible (isDefEq X t) then return some i
  return none
/-- `T.small.eq` of a type with values of its own type inside, and of each type that has them in between (a list of `T`): functions
that call each other, constructor by constructor. -/
def eqOfRec (n : Name) (T : Expr) : MetaM Unit := do
  let types ← recTypes T
  let fn (i : Nat) : Name := if i == 0 then n else n ++ .mkSimple s!"at{i}"
  let me := (← oneOf? types T).getD 0
  let at_ (i : Nat) : Name := fn (if i == me then 0 else if i < me then i + 1 else i)
  let run (s : String) : MetaM Unit := do
    let log ← Core.getMessageLog
    Core.resetMessageLog
    match Parser.runParserCategory (← getEnv) `command s "<leanto equality>" with
    | .ok stx => liftCommandElabM (Command.elabCommand stx)
    | .error e => throwError "no equality for {T}: {e}\n{s}"
    let said ← Core.getMessageLog
    Core.setMessageLog log
    if let some m := said.toList.find? (·.severity == .error) then throwError "no equality for {T}: {m.data}\n{s}"
  let mut defs := #[]
  let mut thms := #[]
  let mut arrs := #[]
  for i in [0:types.size] do
    let X := types[i]!
    let f := at_ i
    let ty ← HostTwin.tyText X
    let .const c vs := X.getAppFn | throwError "no equality for {T}"
    let some (.inductInfo iv) := (← getEnv).find? c | throwError "no equality for {T}"
    let ctors ← iv.ctors.mapM fun cn => do
      forallTelescope (← inferType (mkAppN (mkConst cn vs) X.getAppArgs)) fun ys _ => do
        let data ← dataOf cn (List.range ys.size)
        return (cn, ← ys.toList.zipIdx.mapM fun (y, i) => do
          return (data.contains i, ← oneOf? types (← inferType y)))
    let names (x : String) (fs : List (Bool × Option Nat)) := String.join (fs.zipIdx.map fun ((d, _), i) => if d then s!" {x}{i}" else " _")
    let arms := ctors.map fun (cn, fs) =>
      -- (nested to the right, as the constructor's own theorem has them)
      let rec all : List String → String | [] => "true" | [q] => q | q :: qs => s!"({q} && {all qs})"
      let eqs := fs.zipIdx.filterMap fun ((d, own), i) => if !d then none else
        some (match own with | some j => s!"{at_ j} a{i} b{i}" | none => s!"decide (a{i} = b{i})")
      s!"  | _root_.{cn}{names "a" fs}, _root_.{cn}{names "b" fs} => {all eqs}\n"
    let rest := if ctors.length > 1 then "  | _, _ => false\n" else ""
    defs := defs.push s!"def _root_.{f} : {ty} → {ty} → Bool\n{String.join arms}{rest}"
    let cases := ctors.map fun (cn, fs) =>
      let ihs := fs.zipIdx.filterMap fun ((d, own), i) => if !d then none else own.map fun j => s!", {at_ j ++ `iff} a{i}"
      s!"  | _root_.{cn}{names "a" fs}, b => by cases b <;> simp [_root_.{f}{String.join ihs}]\n"
    thms := thms.push s!"theorem _root_.{f ++ `iff} : ∀ a b : {ty}, _root_.{f} a b = true ↔ a = b\n{String.join cases}"
    if c == ``Array then
      let some (_, some l) := (ctors.head?.bind (·.2.head?)) | throwError "no equality for {T}"
      arrs := arrs.push s!"theorem _root_.{f ++ `small_eqn} (a b : {ty}) : _root_.{f} a b = _root_.{at_ l} a.toList b.toList := by cases a; cases b; simp [_root_.{f}]"
  let block (xs : Array String) : String := if xs.size == 1 then xs[0]! else "mutual\n" ++ "\n".intercalate xs.toList ++ "\nend"
  run (block defs)
  run (block thms)
  for s in arrs do run s
  run s!"theorem _root_.{n}.ok (a b : {← HostTwin.tyText T}) [i : Decidable (a = b)] : @decide (a = b) i = _root_.{n} a b := by\n  rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact (_root_.{n}.iff a b).symm"

/-- `T.small.eq`: equality of a structure or an inductive, field by field, and the proof that it is. -/
def eqOf (T : Expr) : MetaM Name := do
  let .const t _ := T.getAppFn | throwError "no equality for {T}"
  let n := t ++ `small ++ `eq
  let n ← if T.isConst then pure n else pure (n ++ Name.mkSimple (← tyOf T).key)
  if (← getEnv).contains n then return n ++ `ok
  let some (.inductInfo iv) := (← getEnv).find? t | throwError "no equality for {t}"
  if iv.numIndices > 0 then throwError "no equality for {t}: it has an index"
  if iv.isRec || iv.numParams > 0 || iv.all.length > 1 then eqOfRec n T; return n ++ `ok
  let bool := mkConst ``Bool
  let tt := mkConst ``Bool.true; let ff := mkConst ``Bool.false
  let cases (x : Expr) (arm : Name → Array Expr → MetaM Expr) : MetaM Expr := do
    let alts ← iv.ctors.toArray.mapM fun cn => do
      forallTelescope (← inferType (mkConst cn)) fun ys _ => do mkLambdaFVars ys (← arm cn ys)
    return mkAppN (mkConst (mkCasesOnName t) [1]) (#[.lam `x T bool .default, x] ++ alts)
  let value ← withLocalDeclsDND #[(`a, T), (`b, T)] fun xs => do
    mkLambdaFVars xs <| ← cases xs[0]! fun c ys => cases xs[1]! fun c' zs => do
      unless c == c' do return ff
      let eqs ← (← dataOf c (ys.zip zs).toList).toArray.mapM fun (y, z) => do mkDecide (← mkEq y z)
      if eqs.isEmpty then return tt
      return eqs.pop.foldr (fun a b => mkApp2 (mkConst ``Bool.and) a b) eqs.back!
  addDecl <| .defnDecl { name := n, levelParams := [], type := ← mkArrow T (← mkArrow T bool), value
                         hints := .abbrev, safety := .safe }
  enableRealizationsForConst n
  let eq := mkCIdent n; let T' := mkCIdent t
  let stmt ← `(∀ (a b : $T') [i : Decidable (a = b)], @decide (a = b) i = $eq a b)
  let pf ← `(by intro a b i; rw [Bool.eq_iff_iff]; cases a <;> cases b <;> simp [$eq:ident])
  let (stmt, pf) ← Term.TermElabM.run' do
    let stmt ← instantiateMVars (← Term.elabTermEnsuringType stmt (mkSort .zero))
    Term.synthesizeSyntheticMVarsNoPostponing
    let stmt ← instantiateMVars stmt
    let pf ← Term.elabTermEnsuringType pf stmt
    Term.synthesizeSyntheticMVarsNoPostponing
    return (stmt, ← instantiateMVars pf)
  Kernel.addThm { name := n ++ `ok, levelParams := [], type := stmt, value := pf }
  return n ++ `ok

/-- How many times `s` occurs in `e`. -/
partial def countSub (s : Expr) : Expr → Nat
  | e => if e == s then 1 else match e with
    | .app a b => countSub s a + countSub s b
    | .lam _ t b _ | .forallE _ t b _ => countSub s t + countSub s b
    | .letE _ t v b _ => countSub s t + countSub s v + countSub s b
    | .proj _ _ x | .mdata _ x => countSub s x
    | _ => 0

/-- `e` with `x` for `s` where it occurs first. -/
partial def firstSub (s x e : Expr) : Option Expr :=
  if e == s then some x else match e with
    | .app a b => match firstSub s x a with | some a => some (.app a b) | none => (firstSub s x b).map (.app a ·)
    | .lam n t b i => match firstSub s x t with | some t => some (.lam n t b i) | none => (firstSub s x b).map (.lam n t · i)
    | .forallE n t b i => match firstSub s x t with | some t => some (.forallE n t b i) | none => (firstSub s x b).map (.forallE n t · i)
    | .letE n t v b d => match firstSub s x t with
      | some t => some (.letE n t v b d)
      | none => match firstSub s x v with | some v => some (.letE n t v b d) | none => (firstSub s x b).map (.letE n t v · d)
    | .proj n i b => (firstSub s x b).map (.proj n i ·)
    | .mdata m b => (firstSub s x b).map (.mdata m ·)
    | _ => none

/-- `e` with its part `a` named first: `let y := a; e[y]`, equal by definition. `a` is found as it is written (`kabstract`
would unfold every `++` of a long string to compare it); when an instance or a definition hides it (`toString n` is
`Nat.repr n`), that is unfolded first. `once`: of several that are the same, only the first is named, if the others can stay as they are (a
proof about one can't). -/
def nameFirst (e a : Expr) (once := false) : MetaM Expr := do
  let x := mkFVar (← mkFreshFVarId)
  let mut e' := e
  for _ in [0:16] do
    let b := (e'.replace fun s => if s == a then some x else none).abstract #[x]
    if once && countSub a e' > 1 then
      if let some e₁ := firstSub a x e' then
        let t ← inferType a; let one := e₁.abstract #[x]
        -- (whatever `v` is: a proof goes on without its value, and an instance that has `a` in it still is then of another proposition)
        if ← isTypeCorrect (.lam `v t one .default) then return .letE `v t a one false
    if b.hasLooseBVars then return .letE `v (← inferType a) a b false
    let next ← match ← unfoldProjInst? e' with
      | some n => pure (some n)
      | none => delta? e'
    let some n := next | break
    e' := norm n
  throwError "no place for{indentExpr a}\nin{indentExpr e}"

/-- A call of a recursive function of a user's own is in `a`. -/
def hasRecCall (a : Expr) : MetaM Bool := do
  let env ← getEnv
  a.getUsedConstants.anyM fun c => do
    if [`Init, `Std, `Lean, `Leanto].contains (((env.getModuleIdxFor? c).bind fun i => env.header.moduleNames[i.toNat]?).getD .anonymous).getRoot then return false
    isRecursiveDefinition c
/-- `e` in terms of the operations, by a proved equation of `asOp`; a character's number, written down. -/
def asOp? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let .const c _ := e.getAppFn | return none
  let args := e.getAppArgs
  if c == ``Char.toNat then
    if args.size == 1 && args[0]!.isAppOfArity ``Char.ofNat 1 then
      let k := args[0]!.appArg!
      if let some n := (← whnfR k).rawNatLit? <|> k.nat? then
        if n.isValidChar then
          let r := mkRawNatLit n
          return some (r, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) r)
    return none
  let t ← if c == ``Decidable.decide then pure (norm (← instantiateMVars args[0]!)) else pure e
  let .const h _ := t.getAppFn | return none
  let by_ (thm : Name) : MetaM (Option (Expr × Expr)) := do
    let th ← mkConstWithFreshMVarLevels thm
    let (ms, _, stmt) ← forallMetaTelescope (← inferType th)
    let some (_, l, r) := stmt.eq? | return none
    -- the equation may be applied to more arguments
    let k := l.getAppNumArgs
    if args.size < k then return none
    let more := args.extract k args.size
    unless ← withReducibleAndInstances (isDefEq l (mkAppN e.getAppFn (args.extract 0 k))) do return none
    -- proofs are all equal to Lean, so the unifier leaves them open
    for m in l.getAppArgs, a in args do
      if m.isMVar then unless ← m.mvarId!.isAssigned do m.mvarId!.assign a
    for m in ms do
      unless ← m.mvarId!.isAssigned do
        m.mvarId!.assign (← synthInstance (← instantiateMVars (← m.mvarId!.getType)))
    let mut pf ← instantiateMVars (mkAppN th ms)
    for a in more do pf ← mkCongrFun pf a
    let mut r' := (← instantiateMVars (mkAppN r more)).headBeta
    -- an argument that calls the host, or a recursive function, and is used more than once by the equation is computed once
    for a in args.extract 0 k do
      if !a.isLambda && countSub a r' > 1 then if hasHostCall a || (← hasRecCall a) then r' ← nameFirst r' a
    return some (r', pf)
  let tyArg ← if h == ``ForIn.forIn then args[1]?.mapM whnfR else if c == ``Decidable.decide || h ∈ [``Neg.neg, ``Complement.complement, ``Ord.compare, ``Nat.cast, ``BEq.beq, ``GetElem?.getElem!, ``HDiv.hDiv, ``HMod.hMod, ``HAnd.hAnd, ``HOr.hOr, ``HShiftLeft.hShiftLeft] then
      match t.getAppArgs[0]? with | some a => pure (some (← whnf a)) | none => pure none
    else pure none
  for (h', ty, thm) in asOp ++ Str.table do
    unless h' == h do continue
    if ty.isSome && tyArg.bind (·.getAppFn.constName?) != ty then continue
    if let some r ← by_ thm then return some r
  if h == ``Eq && c == ``Decidable.decide then
    if let some T := tyArg then
      if T.constName?.any ([``Nat, ``Int, ``String].contains ·) || !T.getAppFn.isConst then return none
      return ← by_ (← eqOf T)
  return none

/-- The variable that `e` unfolds to through instances (`toString s` of a string). -/
partial def toVar? (e : Expr) (fuel : Nat := 8) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let some e' ← unfoldProjInst? e | return none
  let e' := norm e'
  if e'.isFVar then return some e' else toVar? e' (fuel - 1)

/-- Lean's own collections, whose insides depend on how they were filled, and what to use. -/
def stdOnly : List (Name × Name) :=
  [(`Std.HashMap, ``Leanto.Map), (`Std.TreeMap, ``Leanto.Map), (`Std.DHashMap, ``Leanto.Map), (`Std.DTreeMap, ``Leanto.Map), (`Std.ExtHashMap, ``Leanto.Map),
   (`Std.HashSet, ``Leanto.Set), (`Std.TreeSet, ``Leanto.Set), (`Std.ExtHashSet, ``Leanto.Set)]

/-- What `do` is made of: unfolded in place, as a person would write the `match`. -/
def plumbing : List Name :=
  [``Option.bind, ``Option.map, ``Except.bind, ``Except.pure, ``Except.map, ``Except.mapError, ``Except.toOption, ``Except.tryCatch,
   ``throwThe, ``tryCatchThe, ``Id.run, ``Function.comp, ``Option.elim, ``Option.tryCatch, ``Option.orElse, ``Except.orElseLazy,
   ``StateT.bind, ``StateT.pure, ``StateT.map, ``StateT.get, ``StateT.set, ``StateT.modifyGet, ``StateT.lift, ``StateT.run, ``StateT.run',
   ``ExceptT.bind, ``ExceptT.bindCont, ``ExceptT.pure, ``ExceptT.map, ``ExceptT.mk, ``ExceptT.run, ``ExceptT.lift, ``ExceptT.tryCatch,
   ``OptionT.bind, ``OptionT.pure, ``OptionT.mk, ``OptionT.run, ``OptionT.lift, ``OptionT.fail,
   ``ReaderT.bind, ``ReaderT.pure, ``ReaderT.run, ``ReaderT.read, ``modify, ``getModify]

/-- `r`, which is `e` unfolded, where an argument of `e` that calls a recursive function and is there more than once gets a name:
`max (depth a) (depth b)` would work out each of them twice, at every level of a value, and that is time without end. -/
def onceEach (e r : Expr) : MetaM Expr := do
  let mut r := r
  for a in e.getAppArgs do
    if !a.isLambda && !a.hasLooseBVars && countSub a r > 1 then
      if ← hasRecCall a then r ← nameFirst r a
  return r

mutual
/-- Bool connectives and instance methods are unfolded in place. -/
partial def unfoldSmall? (e : Expr) : MetaM (Option Expr) := do
  let .const c _ := e.getAppFn | return none
  if [``or, ``and, ``not, ``Bool.or, ``Bool.and, ``Bool.not].contains c then
    return (← delta? e).map (·.headBeta)
  if let some e' ← unfoldProjInst? e then return some (← onceEach e e'.headBeta)
  if plumbing.contains c then
    let some e' := (← delta? e).map (·.headBeta) | return none
    -- `throw e >>= f` and `pure a >>= f` are known already
    if let .const m _ := e'.getAppFn then
      if let some i ← getMatcherInfo? m then
        let mut args := e'.getAppArgs
        let mut known := true
        for j in [i.getFirstDiscrPos : i.getFirstDiscrPos + i.numDiscrs] do
          if let some x ← toCtor? args[j]! then args := args.set! j x else known := false
        -- Lean would run the step to find out, and a step can be a search in a table
        if known then if let .reduced r ← Meta.reduceMatcher? (mkAppN e'.getAppFn args) then return some r.headBeta
    return some e'
  return none
/-- The constructor that a step of a `do` is, if it's plain from unfolding it. -/
partial def toCtor? (e : Expr) (fuel : Nat := 8) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let e := norm e
  let .const c _ := e.getAppFn | return none
  if (← getEnv).find? c matches some (.ctorInfo _) then return some e
  let some e' ← unfoldSmall? e | return none
  toCtor? e' (fuel - 1)
end

/-- An `if` on a constant `Bool` (a type class says it: can this type's JSON be null?) is the branch it takes, by
definition; some languages' checkers reject the other one. -/
def known? (c : Name) (as : Array Expr) : MetaM (Option Expr) := do
  unless c == ``ite && as.size ≥ 5 do return none
  let some (_, b, t) := as[1]!.eq? | return none
  if !t.isConstOf ``Bool.true || b.hasFVar || b.hasMVar then return none
  let b ← whnf b
  let some y := if b.isConstOf ``Bool.true then some as[3]! else if b.isConstOf ``Bool.false then some as[4]! else none | return none
  return some (y.beta (as.extract 5 as.size))

/-- `e` with its `match` unfolded as far as a sparse one. -/
partial def toSparse? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e := norm e
  let .const c _ := e.getAppFn | return none
  if let some y ← known? c e.getAppArgs then return some (y, ← mkEqRefl y)
  if let some r ← asOp? e then return some r
  -- `let y ← x; …` that is no monad's: `x` is worked out once
  if c == ``Bind.bind then
    if let #[m, _, a, _, x, f] := e.getAppArgs then
      if (← whnfR m).isAppOf ``Id && f.isLambda && !x.isFVar && f.bindingBody!.hasLooseBVars then
        let r := Expr.letE f.bindingName! a x f.bindingBody! false
        return some (r, ← mkEqRefl r)
  if c == ``Std.Stream.next? then
    if let some t := e.getAppArgs[0]? then if (← whnfR t).isAppOf ``Std.Slice then
      throwError "`for x in xs, y in ys` isn't supported where `ys` is an array: write `y in ys.toList`"
    -- (the ranges `a...b`; `[a:b]` is one that Lean streams as it is)
    if let some t := e.getAppArgs[0]? then
      let t ← whnfR t
      if t.isAppOf ``Std.Iter || t.isAppOf ``Std.IterM then
        throwError "`for x in xs, i in a...b` isn't supported: write the range as `[a:b]`"
  if c == ``ForIn'.forIn' then
    throwError "`for h : x in xs` isn't supported: leave out `h`, and read an array with `xs[i]!` or `xs.getD i 0`"
  if c == ``ForIn.forIn then
    let some m := e.getAppArgs[0]? | return none
    let some xs := e.getAppArgs[1]? | return none
    if !(← whnfR m).isAppOf ``Id then throwError "`for` is supported in `Id.run do …`, and this one is in {m}"
    if xs.isAppOf ``Lean.Loop then
      throwError "`while` and `repeat` aren't supported, since they need not end: write a function that calls itself, or a `for` over a range, with `break`"
    throwError "`for x in xs` is supported where `xs` is a list, an array or one of the ranges `[a:b]`, `[a:b:s]`, `a...b` and `a...=b` of `Nat`s, and this one is of type{indentExpr xs}"
  -- an operation stays as it is: its unfolding could count down from a big number
  if (← op? c e.getAppArgs).isSome then return none
  if let some x ← toVar? e then return some (x, ← mkEqRefl x)
  -- a field of a value that is written out is that field
  if let some pi ← getProjectionFnInfo? c then
    if !pi.fromClass && e.getAppNumArgs == pi.numParams + 1 then
      let x := norm e.appArg!
      let x ← if ← holdsFunctions (← whnf (← inferType x)) then whnf x else pure x
      if x.isAppOf pi.ctorName then
        let y := x.getAppArgs[pi.numParams + pi.i]!
        return some (y, ← mkEqRefl y)
    if !pi.fromClass && e.getAppNumArgs > pi.numParams + 1 then
      let args := e.getAppArgs
      let x ← whnf args[pi.numParams]!
      if x.isAppOf pi.ctorName then
        let y := x.getAppArgs[pi.numParams + pi.i]!.beta (args.extract (pi.numParams + 1) args.size)
        return some (y, ← mkEqRefl y)
  -- an instance's method, when what it stands for has an equation
  if (← op? c e.getAppArgs).isNone && (← arrOp? c e.getAppArgs).isNone then
    if let some e' ← unfoldProjInst? e then
      if let some r ← toSparse? e'.headBeta then return some r
  if (← getMatcherInfo? c).isSome then
    let some e' ← delta? e | return none
    return ← toSparse? (norm e')
  unsparse? e

/-- The arguments of a call that stay in the code: not types, instances, proofs or functions. -/
def isStatic (a : Expr) : MetaM Bool := do
  let t ← whnf (← inferType a)
  -- a variable of function type is a callback the host passed in: a value of the code, not a part of it
  return t.isSort || (t.isForall && !a.isFVar) || (← isProp t) || (← isClass? t).isSome || (← holdsFunctions t)

/-- `@[csimp] theorem : @f = @g`, Lean's own way to say that `g` is the `f` to run, on a function that is not the library's. -/
def csimp? (f : Name) : MetaM (Option Lean.Compiler.CSimp.Entry) := do
  let env ← getEnv
  if let some i := env.getModuleIdxFor? f then
    if [`Init, `Std, `Lean].contains (env.header.moduleNames[i.toNat]!).getRoot then return none
  return (Lean.Compiler.CSimp.ext.getState env).map.find? f

/-- `f`'s equation with its body. A definition that isn't recursive is equal to its body by definition: Lean's own way to
that equation takes twice as long for each part of an interpolated string, and can count down from a number in the body. -/
def unfolding? (f : Name) : MetaM (Option Name) := do
  if (← getEnv).contains (f ++ `small_eqn) then return some (f ++ `small_eqn)
  let some (.defnInfo d) := (← getEnv).find? f | getUnfoldEqnFor? f (nonRec := true)
  if ← isRecursiveDefinition f then return ← getUnfoldEqnFor? f (nonRec := true)
  let n := f ++ `small ++ `unfold
  if (← getEnv).contains n then return some n
  let us := d.levelParams.map mkLevelParam
  let (type, value) ← lambdaTelescope d.value fun xs b => do
    let l := mkAppN (mkConst f us) xs
    let t ← inferType b
    let u ← getLevel t
    return (← mkForallFVars xs (mkApp3 (mkConst ``Eq [u]) t l b), ← mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl [u]) t l))
  Kernel.addThm { name := n, levelParams := d.levelParams, type, value }
  return some n

/-- An equation for `f` whose right side is a loop: the library's, or the one that a `csimp` theorem gives. -/
def loopOf? (f : Name) : MetaM (Option Name) := do
  if let some thm := loopEqn.lookup f then return some thm
  let some e ← csimp? f | return none
  let n := f ++ `small ++ `loop
  if (← getEnv).contains n then return some n
  let info ← getConstInfo e.thmName
  let us := info.levelParams.map mkLevelParam
  let some (_, l, r) := info.type.eq? | throwError "csimp {e.thmName}"
  let (type, value) ← forallTelescope (← inferType l) fun xs _ => do
    let mut pf := mkConst e.thmName us
    for x in xs do pf ← mkCongrFun pf x
    let rhs := mkAppN r xs
    -- a wrapper that only starts the loop is left out
    let body ← if ← isRecursiveDefinition e.toDeclName then pure none else delta? rhs
    let rhs := (body.getD rhs).headBeta
    return (← mkForallFVars xs (← mkEq (mkAppN l xs) rhs), ← mkLambdaFVars xs pf)
  Kernel.addThm { name := n, levelParams := info.levelParams, type, value }
  return some n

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
  let .const c _ := e.getAppFn | do
    if e.getAppFn.isFVar then
      let ty ← whnf (← inferType e.getAppFn)
      if ty.isForall then
        let name ← e.getAppFn.fvarId!.getUserName
        -- a callback is called on all its arguments: the type's arrows, all of them, are the arity
        let arity ← forallTelescope ty fun xs _ => pure xs.size
        if e.getAppNumArgs < arity then
          throwError "`{name}` is a function passed in as a parameter, and it is called here on {e.getAppNumArgs} of its {arity} arguments: a callback may only be called on all of its arguments"
        return .host e.getAppFn e.getAppArgs
    throwError "no rule for{indentExpr e}"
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
    let p := norm p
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
    return .ctor cv.cidx (← dataOf c (args.toList.drop cv.numParams))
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
  if ← dependent c args then
    if ← isRecursiveDefinition c then
      throwError "`{c}` is recursive and takes a proof about its other arguments, which isn't supported: leave the proof out, and test what it says where it is needed (`if h : … then … else …`)"
    let some e' ← delta? e | throwError "a proof or an instance about its arguments{indentExpr e}"
    return ← view e'
  return .call c args
where
  /-- A proof or instance argument that is about the others: the function is not one of the others alone. -/
  dependent (c : Name) (args : Array Expr) : MetaM Bool := do
    if loopEqn.any (·.1 == c) || (← csimp? c).isSome then return false
    let static ← args.mapM isStatic
    forallBoundedTelescope (← inferType (← mkConstWithFreshMVarLevels c)) args.size fun xs _ => do
      for i in [0:xs.size] do
        if static[i]! then
          let t ← inferType xs[i]!
          for j in [0:i] do
            if !static[j]! && t.containsFVar xs[j]!.fvarId! then return true
      return false

end Leanto.Frontend
