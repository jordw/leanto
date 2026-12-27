import Lean
import Leanto.Attr
import Leanto.Core.Strings
import Leanto.Core.Kernel
import Leanto.Core.Names
import Leanto.Frontend.HostTwin
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# Translate and prove (trial, step 1)

`#small f` translates `f`, and what it calls, to the core, and adds for each
function the theorem that its core code evaluates to what the Lean function
returns. Two passes over the same view of the Lean term: `gen` writes the
code; `prove` walks code and term together, one rule per form. Neither is
trusted: the kernel checks the theorem.
-/
namespace Leanto.Frontend
open Leanto.Core
/-- Progress, to the file that `SMALL_TIME` names: Lean holds a command's own output until it ends. -/
def smallLog (s : String) : IO Unit := do
  let some f ← IO.getEnv "SMALL_TIME" | return
  let h ← IO.FS.Handle.mk f .append
  let rss ← try
      let st ← IO.FS.readFile "/proc/self/status"
      pure ((st.splitOn "\n").find? (·.startsWith "VmRSS") |>.getD "")
    catch _ => pure ""
  h.putStrLn s!"{s} [{rss}]"
/-- Human progress on stderr during a long `gen` (flushed per line):
stdout stays machine-readable (`eval`), and the generated files are
unaffected. Mirrors the phase lines `smallLog` writes to SMALL_TIME.
Silent unless `LEANTO_VERBOSE` is set (to anything but `0`): a successful
gen then prints only its one summary line, while errors and warnings stay
visible. -/
def progress (s : String) : IO Unit := do
  if (← IO.getEnv "LEANTO_VERBOSE") == some "0" then return
  if (← IO.getEnv "LEANTO_VERBOSE").isNone then return
  let h ← IO.getStderr
  h.putStrLn s!"leanto: {s}"
  h.flush

/-- Milliseconds as `63.4s`, for progress lines. -/
def secs (ms : Nat) : String := s!"{ms / 1000}.{(ms % 1000) / 100}s"

open Lean Meta Elab Command

/-! ## Quoting -/

/-- A call of a function the host passed in occurs in `e`. -/
def hasHostCall (e : Expr) : Bool := (e.find? fun s => s.isApp && s.getAppFn.isFVar).isSome

/-- The variables of `e` that are functions: what the host passed in, to be called here or by what they are handed to. -/
def hostFns (e : Expr) : MetaM (List FVarId) :=
  (collectFVars {} e).fvarIds.toList.filterM fun x => do
    let some d := (← getLCtx).find? x | return false
    let t ← whnf d.type
    return t.isForall && !(← isProp t) && !(← forallTelescopeReducing t fun _ r => return r.isSort)

/-- Whether an argument of `e` is a function that has a host's function in it: then what `e` calls may call the host, where `e` doesn't
show it (`g f a`, `xs.map f`, `xs.foldl (fun t x => t + f x) 0`). -/
def handsOn (e : Expr) : MetaM Bool :=
  e.getAppArgs.anyM fun a => do
    if (← hostFns a).isEmpty then return false
    let t ← whnf (← inferType a)
    return t.isForall && !(← isProp t) && !(← forallTelescopeReducing t fun _ r => return r.isSort)

/-- The host calls `e` may make on one path, each once, for `checkRepeatedHost`: the calls of a host's function, and those of a function
that is handed one, which Lean merges just the same. -/
partial def hostCallsOnPath (fn : Name) (e : Expr) (once : Bool := true) : MetaM (List Expr) := do
  let e := e.consumeMData
  let repeated (c : Expr) : MetaM Unit := throwError "{fn}: the host function call `{c}` can run more than once on one path: Lean may merge equal calls into one, and then the host would be called a different number of times than in the generated code. Bind the result with `let r := {c}` and use `r`"
  -- `a` then `b` on one path: a call in both runs twice
  let seq (a b : List Expr) : MetaM (List Expr) := do
    for c in b do if a.contains c then repeated c
    return a ++ b
  let seqs (es : List (List Expr)) : MetaM (List Expr) := es.foldlM seq []
  -- one of several alternatives runs: a call in two of them runs once
  let alts (es : List (List Expr)) : List Expr := es.foldl (fun acc l => acc ++ l.filter (!acc.contains ·)) []
  -- the calls of a condition `p`, which `inst` decides. Lean runs `inst`, and the generated code is made from `p`: they have to be the
  -- same calls, in one order. `p`'s are in `inst` where it is one of Lean's own instances, put together as `p` is. A project's own can
  -- compute anything, so it is unfolded to those; that of `x = y` for every `x` and `y` (`deriving DecidableEq`) is given the two sides
  let decided (p inst : Expr) : MetaM (List Expr) := do
    if (← hostFns p).isEmpty && (← hostFns inst).isEmpty then return []
    let env ← getEnv
    let lean (c : Name) : Bool := ((env.getModuleIdxFor? c).bind fun k => env.header.moduleNames[k]?).any fun m =>
      [`Init, `Std, `Leanto].contains m.getRoot
    let rec opened (stop : Expr → Bool) (e : Expr) : Nat → MetaM Expr
      | 0 => return e
      | n + 1 => do
        let e := e.consumeMData
        if e.isAppOf ``inferInstance && e.getAppNumArgs == 2 then opened stop e.appArg! n
        else if stop e || !(e.getAppFn.constName?.any (!lean ·)) then return e
        else match ← unfoldDefinition? e with
          | some e => opened stop e.headBeta n
          | none => return e
    let p ← opened (fun _ => false) p 20
    let i ← opened (fun i => p.isAppOfArity ``Eq 3 && i.getAppNumArgs ≥ 2 && i.appFn!.appArg! == p.appFn!.appArg! && i.appArg! == p.appArg!) inst 20
    let sides := p.isAppOfArity ``Eq 3 && i.getAppFn.isConst && i.getAppNumArgs ≥ 2 && i.appFn!.appArg! == p.appFn!.appArg! && i.appArg! == p.appArg!
    let known := sides || i.getAppFn.constName?.any fun c =>
      lean c && ![``ite, ``dite, ``cond].contains c && !isMatcherCore env c && !(isCasesOnRecursor env c)
    if let some e := p.find? fun e => e.isAppOfArity ``Eq 3 && (e.find? fun x => x.isAppOfArity ``Prod.mk 4 && hasHostCall x).isSome then
      throwError "{fn}: `{e}` compares a pair with a call of a host function in it. Lean makes every call before it compares, and the generated code stops at the first part that differs. Bind the call's result with `let` first, and compare that"
    let shown (cs : List Expr) := cs.filter (·.getAppFn.isFVar)
    let cs ← hostCallsOnPath fn i false
    let ps ← hostCallsOnPath fn p false
    unless known && shown cs == shown ps do
      throwError "{fn}: `{p}` has a call of a host function in it, and is decided by `{inst}`, which may call the host another number of times or in another order than the condition says, as the generated code does. Bind the call's result with `let` first, and compare that"
    return alts [cs, ps]
  -- the arguments of `f`. A proof isn't computed; and `decide p` is given both `p` and what decides it
  let given (f : Expr) (args : Array Expr) : MetaM (List Expr) := do
    -- each parameter that decides another one, and which
    let (decides, props) ← forallBoundedTelescope (← inferType f) args.size fun xs r => do
      let ds ← xs.mapM fun x => do
        let t ← inferType x
        return if t.isAppOfArity ``Decidable 1 then xs.findIdx? (· == t.appArg!) else none
      -- what decides a condition doesn't compute the condition: `isTrue h` is given it, and calls nothing
      let ps ← if r.isAppOf ``Decidable then xs.mapM fun x => return (← inferType x).isProp else pure #[]
      return (ds, ps)
    let mut out := []
    for a in args, i in [0:args.size] do
      if decides.contains (some i) || props[i]?.getD false || (← hostFns a).isEmpty || (← isProof a) then continue
      out ← seq out (← match decides[i]?.join with
        | some k => decided args[k]! a
        | none => hostCallsOnPath fn a false)
    return out
  match e with
  | .lam n t b bi =>
    withLocalDecl n bi t fun x => do
      let cs ← hostCallsOnPath fn (b.instantiate1 x) once
      let closed := cs.filter (!·.containsFVar x.fvarId!)
      if !once && !closed.isEmpty then
        throwError "{fn}: the host function call `{closed.head!}` is inside a function that may run many times, and does not depend on its arguments: Lean may hoist or merge it, and then the host would be called a different number of times. Bind the result with `let r := {closed.head!}` outside it and use `r`"
      return closed
  | .letE n t v b _ =>
    let cv ← hostCallsOnPath fn v once
    withLetDecl n t v fun x => do
      let cb ← hostCallsOnPath fn (b.instantiate1 x) once
      seq cv (cb.filter (!·.containsFVar x.fvarId!))
  | .proj _ _ x => hostCallsOnPath fn x once
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if f.isFVar then
      let cs ← seqs (← args.toList.mapM (hostCallsOnPath fn · false))
      seq cs [e]
    else
    -- in a `for` body a call that reads the element and no variable that the loop changes has nowhere to be bound
    if let (some ``ForIn.forIn, some body) := (f.constName?, args.back?) then
      lambdaBoundedTelescope body 2 fun xs b => do
        if let #[x, vars] := xs then
          for c in ← hostCallsOnPath fn b false do
            if c.containsFVar x.fvarId! && !c.containsFVar vars.fvarId! then
              throwError "{fn}: the host function call `{c}` is in the body of a `for` and reads none of the variables that the loop changes. Lean has the body as a function of the element and then of those variables, so it may move such a call out of the inner one, and binding it with `let` doesn't stop that. Write the loop as a fold whose function takes the element last, `xs.foldl (fun t x => t + f x) 0`, or as a recursive function of your own that passes the variables on as arguments"
    if let some m ← matchMatcherApp? e then
      let d ← seqs (← (m.discrs ++ m.remaining).toList.mapM (hostCallsOnPath fn · false))
      let a ← m.alts.toList.mapM (hostCallsOnPath fn · once)
      seq d (alts a)
    else match f.constName?, args.size with
    | some ``ite, 5 =>
      let c ← decided args[1]! args[2]!
      seq c (alts [← hostCallsOnPath fn args[3]! once, ← hostCallsOnPath fn args[4]! once])
    | some ``dite, 5 =>
      let c ← decided args[1]! args[2]!
      seq c (alts [← hostCallsOnPath fn args[3]! once, ← hostCallsOnPath fn args[4]! once])
    | some ``cond, 4 =>
      let c ← hostCallsOnPath fn args[1]! false
      seq c (alts [← hostCallsOnPath fn args[2]! once, ← hostCallsOnPath fn args[3]! once])
    | some c, _ =>
      if isCasesOnRecursor (← getEnv) c || ((← getEnv).find? c).any (fun i => i matches .recInfo _) then
        if hasHostCall e then
          throwError "{fn}: a host function is called inside `{c}`, which leanto cannot check for calls that Lean may merge: bind the call's result with `let` first"
      let cs ← given f args
      if ← handsOn e then seq cs [e] else return cs
    | none, _ => seqs ((← hostCallsOnPath fn f false) :: (← args.toList.mapM (hostCallsOnPath fn · false)))
  | _ => return []

/-- Refuses a definition in which the same host call (the same callback on equal arguments) can run twice on one
path: Lean's compiler merges equal calls, so it would call the host once where the generated code calls it twice.
Equal calls in different branches of one `if` or `match` are fine. -/
def checkRepeatedHost (fn : Name) (rhs : Expr) : MetaM Unit := do
  lambdaTelescope rhs fun _ b => do
    unless (← hostFns b).isEmpty do discard <| hostCallsOnPath fn b

/-- `(fun x => b) a` with a call of a host function in `a`, as `let x := a; b`: Lean computes the argument once, and
the host is called as often as Lean calls it, not once for each place `x` is used. -/
def betaLet? (e : Expr) : Option Expr :=
  match e.getAppFn, e.getAppArgs[0]? with
  | .lam n ty b _, some a =>
    if e.isApp && !a.isLambda && hasHostCall a then
      some (.letE n ty a (mkAppN b ((e.getAppArgs.extract 1 e.getAppNumArgs).map (·.liftLooseBVars 0 1))) false)
    else none
  | _, _ => none

/-- `#[]`. -/
def isEmptyArray (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOf ``Array.empty || e.isAppOf ``Array.mkEmpty || e.isAppOf ``Array.emptyWithCapacity ||
    ((e.isAppOf ``List.toArray || e.isAppOf ``Array.mk) && e.appArg!.consumeMData.isAppOf ``List.nil)

/-- `e` beta-reduced at its head, through annotations. -/
partial def norm (e : Expr) : Expr :=
  let e := e.consumeMData
  let f := e.getAppFn
  if f.isMData then norm (mkAppN f.consumeMData e.getAppArgs)
  -- a local function (`do` makes them), a condition or a slice is written where it is used
  else if e.isLet && (e.letType!.isForall || e.letType!.isSort || e.letType!.isConstOf ``String.Slice) then norm (e.letBody!.instantiate1 e.letValue!)
  -- an empty array is written where it is used: TypeScript and Python can't tell what a variable that has one is an array of
  else if e.isLet && isEmptyArray e.letValue! then norm (e.letBody!.instantiate1 e.letValue!)
  -- a `let` of a host call that its body never reads: Lean's compiler drops it, so the host is not called
  else if e.isLet && !e.letBody!.hasLooseBVar 0 && hasHostCall e.letValue! then norm (e.letBody!.lowerLooseBVars 1 1)
  else if f.isLambda && e.isApp then (match betaLet? e with | some l => l | none => norm e.headBeta) else e

/-- `e` with every non-recursive `let` of function type (not a Prop) substituted
into its body, and every application of a lambda beta-reduced, at every
depth, under binders too. Zeta and beta are definitional, so the kernel
proofs are unaffected; a let-bound function (`let f := fun …; …`, or a
partial application `let g := h x`) then reaches `view` either as the lambda
itself (when passed straight to a library function) or inlined at its call
sites. A `let` of Prop type is left alone: it is a proof, not a function. -/
partial def zeta : Expr → MetaM Expr
  | .letE n ty v b d => do
    let v' ← zeta v
    let t ← whnf ty
    if !d && t.isForall && !(← isProp ty) then zeta (b.instantiate1 v')
    else if !d && (t.isSort || ty.isConstOf ``String.Slice) then zeta (b.instantiate1 v')
    else return .letE n (← zeta ty) v' (← zeta b) d
  | .app f a => do
    let e := Expr.app (← zeta f) (← zeta a)
    if e.getAppFn.isLambda then (match betaLet? e with | some l => zeta l | none => zeta e.headBeta) else return e
  | .lam n ty b bi => return .lam n (← zeta ty) (← zeta b) bi
  | .forallE n ty b bi => return .forallE n (← zeta ty) (← zeta b) bi
  | .proj t i s => return .proj t i (← zeta s)
  | .mdata _ s => zeta s
  | e => return e

/-- A type without `Id`, which `do` leaves around it. -/
partial def noId (t : Expr) : Expr := t.replace fun
  | .app (.const ``Id _) a => some (noId a)
  | _ => none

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
  | .host f es => mkApp2 (mkConst ``E.host) (qE f) (mkL (mkConst ``E) (es.map qE))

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
  | ``List.toArray, #[_, xs] => mk .arrOfList [xs] ``Op.arrOfList_ok #[xs]
  | ``Array.mk, #[_, xs] => mk .arrOfList [xs] ``Op.arrOfList_ok #[xs]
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

/-- `e` with its part `a` named first: `let y := a; e[y]`, equal by definition. `a` is found as it is written (`kabstract`
would unfold every `++` of a long string to compare it); when an instance or a definition hides it (`toString n` is
`Nat.repr n`), that is unfolded first. -/
def nameFirst (e a : Expr) : MetaM Expr := do
  let x := mkFVar (← mkFreshFVarId)
  let mut e' := e
  for _ in [0:16] do
    let b := (e'.replace fun s => if s == a then some x else none).abstract #[x]
    if b.hasLooseBVars then return .letE `v (← inferType a) a b false
    let next ← match ← unfoldProjInst? e' with
      | some n => pure (some n)
      | none => delta? e'
    let some n := next | break
    e' := norm n
  throwError "no place for{indentExpr a}\nin{indentExpr e}"

/-- How many times `s` occurs in `e`. -/
partial def countSub (s : Expr) : Expr → Nat
  | e => if e == s then 1 else match e with
    | .app a b => countSub s a + countSub s b
    | .lam _ t b _ | .forallE _ t b _ => countSub s t + countSub s b
    | .letE _ t v b _ => countSub s t + countSub s v + countSub s b
    | .proj _ _ x | .mdata _ x => countSub s x
    | _ => 0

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
  let tyArg ← if h == ``ForIn.forIn then args[1]?.mapM whnfR else if c == ``Decidable.decide || h ∈ [``Neg.neg, ``Ord.compare, ``Nat.cast, ``BEq.beq, ``GetElem?.getElem!] then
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
  /-- the target has `c ? a : b` (`Leanto.Verification.ToJS.Cfg.forms`) -/
  forms : Bool := true
  fns : Array Fn := #[]
  /-- being translated: Lean function, static arguments, name, captures, dynamic arguments -/
  stack : List (Name × Array (Option Expr) × String × Array Expr × Array Expr) := []
  recs : NameSet := {}
  /-- the function names taken, and the variable names taken in the function being translated -/
  taken : NameSet := {}
  vars : NameSet := {}
  /-- the variable names of all functions, and the names that functions others call must have -/
  used : NameSet := {}
  outside : NameSet := {}
  roots : List Name := []
  /-- the translated function of a Lean function without static arguments -/
  plain : NameMap String := {}
  /-- the translated functions without captures: Lean function, static arguments, name -/
  shared : List (Name × Array (Option Expr) × String) := []
  types : Array TyInfo := #[]
  /-- for the doc comments: what to say of a Lean function beside what its source does -/
  notes : List (Name × List String) := []
  /-- Cross-model generation (models item 7): core functions (by their plain
  names) and types (by their Lean names) owned by a dependency model, which
  the printers omit -- the dependency's own file carries them, exported as
  its core layer, and this model's file imports that file instead. -/
  omitFns : List String := []
  omitTypes : List Name := []
  /-- of `omitTypes`, those that the file which has them also has in the form for the host: here too the functions' form is `<Name>Core` -/
  coreTypes : List Name := []
  /-- The dependency models (model, module) this model's file imports. -/
  deps : List (Name × Name) := []
  /-- Host twins (gen's `hostTwins`): an exported function whose signature has lists, by
  its name, and the name of its twin over arrays, which its printed wrapper calls. -/
  twins : List (String × String) := []
  /-- Types of the user's with a host twin (which prints under their name): the printers
  print no mirror of their own for them. -/
  twinTypes : List Name := []

abbrev M := StateRefT St MetaM
abbrev Ctx := List (Expr × String)

/-- `base`, or `base2`, … when it is taken. -/
partial def free (taken : Name → Bool) (base : String) (k : Nat := 1) : String :=
  let n := if k == 1 then base else s!"{base}{k}"
  if taken n.toName then free taken base (k + 1) else n

def clean (n : Name) : String :=
  let s := match n.eraseMacroScopes with | .str _ t => t | _ => "x"
  let s := String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')
  let s := if s == "" || s.front.isDigit then "x" ++ s else s
  -- words some target language reserves
  if s ∈ ["default", "new", "var", "let", "const", "class", "function", "return", "switch", "case", "in", "type",
      "range", "func", "map", "for", "if", "else", "while", "do", "this", "null", "true", "false", "enum"] then s ++ "_" else s

def fresh (n : Name) : M String := do
  let st ← get
  -- nor the name of a function, which the code could not call any more
  let x := free (fun x => st.vars.contains x || st.taken.contains x || st.outside.contains x) (clean n)
  modify fun s => { s with vars := s.vars.insert x.toName, used := s.used.insert x.toName }
  return x

/-- A function's own name: after its type's, when it belongs to one. (`Leanto.Core.Loop`
functions keep their `Loop_` names: as `Leanto.Core.Loop` they sat under the JS
`Loop` inductive's name, so this branch named them.) -/
def own (env : Environment) (lower : String → String) (f : Name) : String :=
  -- (`f'` is a name in Lean alone; `clean` does it for what isn't a type's)
  String.ofList <| (match f with
  | .str (.str (.str _ t) "small") "eq" | .str (.str (.str (.str _ t) "small") "eq") _ => s!"{t}_eq"
  | .str (.str _ t) "small_onto" => s!"{t}_onto"
  | .str p@(.str _ t) n =>
    if env.find? p matches some (.inductInfo _) || p == `Leanto.Core.Loop then s!"{t}_{clean (.str .anonymous n)}"
    else if t.startsWith "instBEq" then s!"{t.drop 7}_{clean (.str .anonymous n)}"
    else if t.startsWith "inst" then s!"{lower (t.drop 4).toString}_{clean (.str .anonymous n)}"
    else clean (.str .anonymous n)
  | _ => clean f).toList.map fun c => if "'!?".contains c then '_' else c

def freshFn (f : Name) (outer : List String) (hint : String := "") : M String := do
  let env ← getEnv
  let lower (t : String) : String := match t.toList with | c :: cs => String.ofList (c.toLower :: cs) | [] => t
  let base := match f, outer with
    -- library code is named after the function that uses it
    | .str _ "small_onto", o :: _ => s!"{o}_onto"
    | .str _ n, o :: _ => if f.getRoot ∈ [`List, `Array, `Option, `Nat] || f.getPrefix == `Leanto.Core.Loop then s!"{o}_{clean (.str .anonymous n)}" else own env lower f
    | _, _ => own env lower f
  -- a specialisation's copy is named for the known function it was specialised
  -- to (`applyTwice_inc`, `applyTwice_addK_5`): the `_` keeps one name from
  -- spelling another, and `free` below still
  -- bumps the name when it is taken, so copies never clash
  let base := if hint == "" then base else base ++ "_" ++ hint
  let st ← get
  -- a function of the public ones keeps its name, however a language writes it (`split_onto`): a helper gets another
  let plain (x : String) : String := ((x.replace "_" "").map Char.toLower)
  let roots := if st.roots.contains f then [] else st.roots.map fun r => plain (own env lower r)
  let x := free (fun x => st.taken.contains x || (!st.roots.contains f && (st.used.contains x || st.outside.contains x || roots.contains (plain x.toString)))) base
  modify fun s => { s with taken := s.taken.insert x.toName }
  return x

def mkEnc (e : Expr) : MetaM Expr := do
  let t := noId (← inferType e)
  mkAppOptM ``Leanto.Core.enc #[some t, none, some e]

/-- Whether a value of type `T` has values of `T` inside of other types' values. -/
def isNested (T : Expr) : MetaM Bool := do
  let some t := T.getAppFn.constName? | return false
  let some (.inductInfo iv) := (← getEnv).find? t | return false
  return (← recTypes T).size > iv.all.length

/-- The name of `T`'s encoding. -/
def encName (T : Expr) : MetaM Name := do
  let n := T.getAppFn.constName! ++ `small ++ `enc
  if T.isConst then return n else return n ++ Name.mkSimple (← tyOf T).key
/-- What constructor `cn` makes of the encodings of its fields. An array is that of the list that it is made of. -/
def conOf (cn : Name) (vs : List Expr) : MetaM Expr := do
  let some (.ctorInfo cv) := (← getEnv).find? cn | unreachable!
  if cn == ``Array.mk then return mkApp (mkConst ``V.ofList) vs[0]!
  return mkApp2 (mkConst ``V.con) (mkRawNatLit cv.cidx) (mkL (mkConst ``V) vs)
/-- `conOf` of equal parts: `a = b` for each of them, by `hs`. -/
def conCongr (cn : Name) (hs : List Expr) : MetaM Expr := do
  let some (.ctorInfo cv) := (← getEnv).find? cn | unreachable!
  let V := mkConst ``V
  let mut l ← mkEqRefl (mkApp (mkConst ``List.nil [0]) V)
  for h in hs.reverse do l ← mkCongr (← mkCongrArg (mkApp (mkConst ``List.cons [0]) V) h) l
  mkCongrArg (mkApp (mkConst ``V.con) (mkRawNatLit cv.cidx)) l

/-- The encoding of a structure or an inductive, at given type arguments, and of those that it is declared together with. By
recursion, where a type has fields of its own. Of a value that has others of its type inside of a list (or another type) this isn't by
definition the list's encoding: a theorem for each constructor says that it is (`conEq`). -/
def encInstance (T : Expr) : MetaM Unit := do
  let .const t us := T.getAppFn | throwError "not a type with constructors{indentExpr T}"
  let some (.inductInfo iv) := (← getEnv).find? t | throwError "not a type with constructors{indentExpr T}"
  if iv.numIndices > 0 then throwError "a type with an index is not supported yet: {t}"
  let types ← recTypes T
  for X in types.extract iv.all.length types.size do
    let some (.recInfo r) := (← getEnv).find? (mkRecName (X.getAppFn.constName?.getD .anonymous)) | throwError "no encoding for{indentExpr X}"
    if r.numMotives != 1 then throwError "a type made of itself inside of another one that is, too, isn't supported yet:{indentExpr X}"
  let own (y : Expr) : MetaM (Option Nat) := do oneOf? types (← inferType y)
  let some (.recInfo rv) := (← getEnv).find? (mkRecName t) | unreachable!
  -- each constructor's part of the recursion: its fields, and then the encodings of those that recursion goes on with
  let motives ← types.mapM fun X => withLocalDeclD `x X fun x => mkLambdaFVars #[x] (mkConst ``V)
  let ctorsOf (X : Expr) : MetaM (List (Name × Expr)) := do
    let .const c vs := X.getAppFn | throwError "not a type with constructors{indentExpr X}"
    let some (.inductInfo iv) := (← getEnv).find? c | throwError "no encoding for{indentExpr X}"
    iv.ctors.mapM fun cn => return (cn, mkAppN (mkConst cn vs) X.getAppArgs)
  let minors ← types.flatMapM fun X => do
    (← ctorsOf X).toArray.mapM fun (cn, k) => do
      forallTelescope (← inferType k) fun ys _ => do
        let rs ← ys.filterM fun y => return (← own y).isSome
        withLocalDeclsDND (rs.map fun _ => (`e, mkConst ``V)) fun es => do
          let part (y : Expr) : MetaM Expr := match rs.idxOf? y with | some i => pure es[i]! | none => mkEnc y
          mkLambdaFVars (ys ++ es) (← conOf cn (← (← dataOf cn ys.toList).mapM part))
  let recOf (i : Nat) : Expr :=
    let n := match iv.all[i]? with | some a => mkRecName a | none => .str iv.all.head! s!"rec_{i - iv.all.length + 1}"
    mkAppN (mkConst n (1 :: us)) (T.getAppArgs ++ motives ++ minors)
  let _ := rv
  let block := iv.all.length
  for i in [0:block] do
    let X := types[i]!
    let n ← encName X
    addDecl <| .defnDecl { name := n, levelParams := [], type := mkApp (mkConst ``Enc) X
                           value := mkApp2 (mkConst ``Enc.mk) X (← withLocalDeclD `x X fun x => mkLambdaFVars #[x] (mkApp (recOf i) x))
                           hints := .abbrev, safety := .safe }
    setReducibilityStatus n .reducible
    addInstance n .global 1000
/-- That the encodings that a recursion makes are the types' own: for each of `types` after the block's, and then each constructor. -/
def encEqs (ensure : Expr → MetaM Unit) (T : Expr) : MetaM Unit := do
  let t := T.getAppFn.constName!
  let some (.inductInfo iv) := (← getEnv).find? t | unreachable!
  let types ← recTypes T
  let block := iv.all.length
  if types.size == block then return
  let base ← encName types[0]!
  let recAt (i : Nat) (x : Expr) : MetaM Expr := do
    let some f ← unfoldDefinition? (← mkAppOptM ``enc #[some types[0]!, none, some (← mkFreshExprMVar types[0]!)]) | unreachable!
    let r ← withTransparency .instances (whnf f)
    let .const _ ls := r.getAppFn | throwError "no recursion for{indentExpr T}"
    let n := match iv.all[i]? with | some a => mkRecName a | none => .str iv.all.head! s!"rec_{i - block + 1}"
    return mkApp (mkAppN (mkConst n ls) r.getAppArgs.pop) x
  let eqName (i : Nat) : Name := base ++ .mkSimple s!"eq_{i}"
  let own (y : Expr) : MetaM (Option Nat) := do oneOf? types (← inferType y)
  -- `the recursion's = the type's own`, of a field
  let part (self : Option (Nat × Expr)) (y : Expr) : MetaM Expr := do
    match ← own y with
    | none => mkEqRefl (← mkEnc y)
    | some i =>
      if i < block then return ← mkEqRefl (← mkEnc y)
      if let some (j, h) := self then if i == j then return h
      return mkApp (mkConst (eqName i)) y
  let made (cn : Name) (hs : List Expr) : MetaM Expr :=
    if cn == ``Array.mk then mkAppM ``V.ofList_eq #[hs[0]!] else conCongr cn hs
  for i in [block:types.size] do ensure types[i]!
  -- those inside first
  let mut left := (List.range types.size).drop block
  while !left.isEmpty do
    let mut next := []
    let mut err := m!""
    for i in left do
      try
        let X := types[i]!
        let .const c vs := X.getAppFn | unreachable!
        let some (.inductInfo jv) := (← getEnv).find? c | unreachable!
        let some (.recInfo jr) := (← getEnv).find? (mkRecName c) | unreachable!
        unless jr.numMotives == 1 do unreachable!
        let motive ← withLocalDeclD `x X fun x => do mkLambdaFVars #[x] (← mkEq (← recAt i x) (← mkEnc x))
        let minors ← jv.ctors.toArray.mapM fun cn => do
          let k := mkAppN (mkConst cn vs) X.getAppArgs
          forallTelescope (← inferType k) fun ys _ => do
            let rs ← ys.filterM fun y => return (← oneOf? #[X] (← inferType y)).isSome
            withLocalDeclsDND (← rs.mapM fun y => return (`ih, motive.beta #[y])) fun hs => do
              let es ← (← dataOf cn ys.toList).mapM fun y => part ((rs.idxOf? y).map fun k => (i, hs[k]!)) y
              mkLambdaFVars (ys ++ hs) (← made cn es)
        let value ← withLocalDeclD `x X fun x => mkLambdaFVars #[x] (mkAppN (mkConst (mkRecName c) (0 :: vs)) (X.getAppArgs ++ #[motive] ++ minors ++ #[x]))
        let type ← withLocalDeclD `x X fun x => mkForallFVars #[x] (motive.beta #[x])
        Kernel.addThm { name := eqName i, levelParams := [], type, value }
      catch e => next := next ++ [i]; err := e.toMessageData
    if next.length == left.length then throwError err
    left := next
  for X in types.extract 0 block do
    let .const c vs := X.getAppFn | unreachable!
    let some (.inductInfo jv) := (← getEnv).find? c | unreachable!
    let n ← encName X
    for cn in jv.ctors do
      let k := mkAppN (mkConst cn vs) X.getAppArgs
      let (type, value) ← forallTelescope (← inferType k) fun ys _ => do
        let fs ← dataOf cn ys.toList
        return (← mkForallFVars ys (← mkEq (← mkEnc (mkAppN k ys)) (← conOf cn (← fs.mapM mkEnc))), ← mkLambdaFVars ys (← conCongr cn (← fs.mapM (part none))))
      Kernel.addThm { name := n ++ .mkSimple cn.getString!, levelParams := [], type, value }
    -- of a structure, by its fields
    if let [cn] := jv.ctors then
      let some (.ctorInfo cv) := (← getEnv).find? cn | unreachable!
      let (type, value) ← withLocalDeclD `x X fun x => do
        let motive ← withLocalDeclD `x X fun x => do
          mkLambdaFVars #[x] (← mkEq (← mkEnc x) (← conOf cn (← (← dataOf cn (List.range cv.numFields)).mapM fun j => mkEnc (mkProj c j x))))
        let minor := mkAppN (mkConst (n ++ .mkSimple cn.getString!)) #[]
        let value := mkAppN (mkConst (mkCasesOnName c) (0 :: vs)) (X.getAppArgs ++ #[motive, x, minor])
        return (← mkForallFVars #[x] (motive.beta #[x]), ← mkLambdaFVars #[x] value)
      Kernel.addThm { name := n ++ `parts, levelParams := [], type, value }

/-- `enc (k …) = .con i [enc …]`, where that isn't so by definition. -/
def conEq? (e : Expr) : MetaM (Option Expr) := do
  let .const k _ := e.getAppFn | return none
  let some (.ctorInfo cv) := (← getEnv).find? k | return none
  let T ← whnf (← inferType e)
  unless T.getAppFn.isConst do return none
  let n := (← encName T) ++ .mkSimple k.getString!
  unless (← getEnv).contains n do return none
  return some (mkAppN (mkConst n) (e.getAppArgs.extract cv.numParams e.getAppNumArgs))

/-- `enc_instance T`: the encoding of `T`. -/
elab "enc_instance " id:ident : command => liftTermElabM do encInstance (mkConst (← realizeGlobalConstNoOverloadWithInfo id))

/-- The encodings of the types of `t` that have none, inner types first. -/
partial def ensureEnc (t : Expr) : MetaM Unit := do
  let t ← whnf t
  if (← synthInstance? (mkApp (mkConst ``Enc) t)).isSome then return
  let .const c us := t.getAppFn | throwError "no encoding for{indentExpr t}"
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "no encoding for{indentExpr t}"
  let types ← recTypes t
  for a in ← typeArgs t do ensureEnc a
  if [``List, ``Option, ``Prod, ``Array].contains c then return
  -- (those of its block and those that have one inside: `encInstance`)
  for X in types do
    let .const d vs := X.getAppFn | continue
    let some (.inductInfo jv) := (← getEnv).find? d | continue
    for cn in jv.ctors do
      forallTelescope (← inferType (mkAppN (mkConst cn vs) X.getAppArgs)) fun ys _ => do
        for y in ← dataOf cn ys.toList do
          unless (← oneOf? types (← inferType y)).isSome do ensureEnc (← inferType y)
  let _ := (us, iv)
  encInstance t
  encEqs ensureEnc t

def ensureIfAny (t : Expr) : MetaM Unit := do
  let s ← saveState
  try ensureEnc t catch _ => s.restore

/-- Record `t`, and the types its values are made of. -/
partial def regTy (t : Expr) : M Unit := do
  let t ← whnf t
  if let .forallE _ a b _ := t then
    regTy a; regTy b; return
  let .const c _ := t.getAppFn | return
  if c == ``Array then return ← regTy t.appArg!
  let .data l ← tyOf t | return
  if l == "Bool" then return
  if let some ti := (← get).types.find? (·.label == l) then
    unless ti.lean.getAppFn.constName? == some c do throwError "leanto can't tell the types `{c}` and `{ti.lean.getAppFn}` apart: rename one"
    return
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "not a type with constructors{indentExpr t}"
  ensureEnc t
  modify fun s => { s with types := s.types.push { label := l, lean := t, ctors := [] } }
  let ctors ← iv.ctors.mapM fun cn => do
    let ct ← instantiateForall (← inferType (mkConst cn t.getAppFn.constLevels!)) (t.getAppArgs.extract 0 iv.numParams)
    forallTelescope ct fun ys _ => do
      let mut fs := []
      for y in ← dataOf cn ys.toList do
        let n := clean (← y.fvarId!.getUserName)
        let n := free (fun x => x == `tag || fs.any fun (p : String × Ty) => p.1.toName == x) n
        let yt ← inferType y
        regTy yt
        fs := fs ++ [(n, ← tyOf yt)]
      return (cn.getString!, fs)
  modify fun s => { s with types := s.types.map fun ti => if ti.label == l then { ti with ctors } else ti }
  -- a parameter that no field has a value of: the host's code names that type too, so it is declared (one that can't be is left out)
  for a in ← typeArgs t do
    let s ← get
    try regTy a catch _ => set s

def label (t : Expr) : M String := do
  regTy t
  match ← tyOf t with
  | .data l => return l
  | .arr _ => throwError "a `match` on the constructor of an array (`⟨xs⟩`) isn't supported: match on `a.toList`, or read it with `a.size` and `a[i]!`, `a[i]?` or `a.getD`"
  | _ => throwError "a type without constructors{indentExpr t}"

/-- The static part of a call's arguments, the free variables it captures, and the rest. -/
def split (args : Array Expr) : MetaM (Array (Option Expr) × Array Expr × Array Expr) := do
  let mut st := #[]; let mut dyn := #[]; let mut caps := #[]
  for a in args do
    if a.isApp && a.getAppFn.isFVar && (← whnf (← inferType a)).isForall && !(← isProp (← inferType a)) then
      let g ← a.getAppFn.fvarId!.getUserName
      throwError "`{g}` is a function passed in as a parameter, and `{a}` applies it to only some of its arguments: a callback may only be called on all of its arguments"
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

/-- A variable, or a field of one: what a `match` in an expression can be on. -/
def path : E → Bool | .var _ => true | .field _ _ e => path e | _ => false

/-- Code that the targets write as statements: it can't be an argument in place. -/
partial def big (forms : Bool) : E → Bool
  | .let_ .. => true
  | .case l s arms => arms.length > 2 || (l != "Bool" && !path s) || big forms s || (arms.any fun (_, b) => big forms b || (b matches .case ..)) ||
    -- with a constant on one side it is `&&` or `||`
    (!forms && !(arms.any fun (_, b) => (b matches .con "Bool" _ _)))
  | _ => false

/-- The names of a function's, or a constructor's, last `n` arguments. -/
def argNames (c : Name) (n : Nat) : MetaM (List Name) := do
  forallTelescope (← inferType (← mkConstWithFreshMVarLevels c)) fun xs _ => do
    return (← xs.toList.mapM (·.fvarId!.getUserName)).drop (xs.size - n)

/-- A declaration translation may reach but need not be public across a
model boundary: constructors, projections, instances and generated
matchers/recursors are machinery, not a model's operations. -/
def modelMachinery (env : Environment) (f : Name) : MetaM Bool := do
  if (← getProjectionFnInfo? f).isSome then return true
  match env.find? f with
  | some (.ctorInfo _) => return true
  | some (.recInfo _) => return true
  | _ =>
    -- by what Lean records about the declaration, never by its spelling: a
    -- helper named `installFee` is an operation, not an instance
    return (← isInstance f) || (← isMatcher f) || isAuxRecursor env f ||
      isNoConfusion env f || f.hasMacroScopes || f.isInternalDetail

/-- The arguments that `f` is given by its calls of itself. -/
partial def ownCalls (f : String) : E → List (List E)
  | .call g ts => (if g == f then [ts] else []) ++ ts.flatMap (ownCalls f)
  | .let_ _ a b => ownCalls f a ++ ownCalls f b
  | .con _ _ ts | .prim _ ts => ts.flatMap (ownCalls f)
  | .host g ts => ownCalls f g ++ ts.flatMap (ownCalls f)
  | .case _ s arms => ownCalls f s ++ arms.flatMap fun (_, b) => ownCalls f b
  | .field _ _ s => ownCalls f s
  | _ => []

/-- The arguments `ys` of a recursive function that say how deep it goes: the one that Lean's own recursion is on, or else those
that each of its calls of itself changes. `app`: the call with those arguments, `g`: its name. -/
def deepIn (f : Name) (app : Expr) (ys : Array Expr) (g : String) (params : List String) (code : E) : MetaM (List Nat) := do
  let on := (Elab.Structural.eqnInfoExt.find? (← getEnv) f).bind fun i => app.getAppArgs[i.recArgPos]?.bind (ys.idxOf? ·)
  if let some i := on then return [i]
  let calls := ownCalls g code
  return (List.range ys.size).filter fun i => calls.all fun ts => match ts[i]?, params[i]? with
    | some (.var x), some p => x != p
    | _, _ => true

/-- A type of a user's own with fields of its own type. -/
def ownRecursive (t : Expr) : MetaM Bool := do
  let some c := (← whnf t).getAppFn.constName? | return false
  let env ← getEnv
  if [`Init, `Std, `Lean, `Leanto].contains (((env.getModuleIdxFor? c).bind fun i => env.header.moduleNames[i.toNat]?).getD .anonymous).getRoot then return false
  return env.find? c matches some (.inductInfo { isRec := true, .. })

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

/-- A condition, as the Bool it decides. -/
partial def genCond (ρ : Ctx) (c inst : Expr) : M E := do
  if let some (_, b, t) := c.eq? then if t.isConstOf ``Bool.true then return ← gen ρ b
  gen ρ (mkApp2 (mkConst ``Decidable.decide) c inst)

/-- A call to `g` somewhere not in tail position (root, let-body and
case arms are tail positions; arguments are not). -/
partial def nonTailCall (g : String) : E → Bool → Bool
  | .call f args, tail => (f == g && !tail) || args.any (nonTailCall g · false)
  | .let_ _ e b, tail => nonTailCall g e false || nonTailCall g b tail
  | .case _ e arms, _ => nonTailCall g e false || arms.any (fun (_, b) => nonTailCall g b true)
  | .con _ _ args, _ => args.any (nonTailCall g · false)
  | .field _ _ e, _ => nonTailCall g e false
  | .prim _ args, _ => args.any (nonTailCall g · false)
  | _, _ => false

/-- Subexpressions matching `p`, outermost first. -/
partial def collectAppsB (p : Expr → Bool) : Expr → List Expr
  | .app a b => (if p (.app a b) then [.app a b] else []) ++ collectAppsB p a ++ collectAppsB p b
  | .lam _ t b _ => collectAppsB p t ++ collectAppsB p b
  | .letE _ t v b _ => collectAppsB p t ++ collectAppsB p v ++ collectAppsB p b
  | .proj _ _ s => collectAppsB p s
  | .mdata _ s => collectAppsB p s
  | e => if p e then [e] else []

/-- Replace every occurrence of the exact subterm `from` by `to`. -/
partial def replSubB (src to : Expr) : Expr → Expr
  | e => if e == src then to
    else match e with
      | .app a b => .app (replSubB src to a) (replSubB src to b)
      | .lam n t b bi => .lam n (replSubB src to t) (replSubB src to b) bi
      | .letE n t v b d => .letE n (replSubB src to t) (replSubB src to v) (replSubB src to b) d
      | .proj t i s => .proj t i (replSubB src to s)
      | .mdata m s => .mdata m (replSubB src to s)
      | e => e

/-- Nested `Prod` of the given types (right-associated, `Unit` for []). -/
partial def prodTyB : List Expr → Expr
  | [] => mkConst ``Unit
  | [t] => t
  | t :: r => mkApp2 (mkConst ``Prod) t (prodTyB r)

/-- The `i`-th component of a packed value. -/
partial def projOfB (p : Expr) : Nat → Nat → Expr
  | 0, _ => p
  | 1, _ => p
  | _, 0 => .proj ``Prod 0 p
  | n + 2, i + 1 => projOfB (.proj ``Prod 1 p) (n + 1) i

/-- Pack values into the nested-prod shape of `prodTyB`. -/
partial def packValB : List Expr → MetaM Expr
  | [] => pure (mkConst ``Unit.unit)
  | [v] => pure v
  | v :: r => do
    let tv ← inferType v
    let trs ← r.mapM inferType
    let pv ← packValB r
    mkAppM ``Prod.mk #[tv, prodTyB trs, v, pv]

/-- For a function `f` that calls itself for the rest of the list that it makes, `x :: f rest`: the theorem `f args = f.small_onto args []`,
where `f.small_onto args acc` is what `acc` was made from, last first, and then `f args`. Its own equation (`small_eqn`) has each such call
last, so it is a loop. None if `f` calls itself in another way too, or never so. -/
partial def consLoop? (f eqn : Name) : MetaM (Option Name) := do
  let n := f.str "small_onto"
  if (← getEnv).contains (n ++ `start) then return some (n ++ `start)
  let info ← getConstInfo f
  let us := info.levelParams.map mkLevelParam
  let calls (e : Expr) : Bool := (e.find? (·.isConstOf f)).isSome
  let conses ← IO.mkRef 0
  let s ← saveState
  try
    forallTelescope (← inferType (mkConst eqn us)) fun xs t => do
      let some (β, l, r) := t.eq? | return none
      let β ← whnfR β
      unless β.isAppOf ``List && l.getAppArgs == xs && l.isAppOf f && calls r do return none
      let u := β.getAppFn.constLevels!
      let onto (acc e : Expr) : Expr := mkApp3 (mkConst ``List.reverseAux u) β.appArg! acc e
      let abort {α} : MetaM α := throwError "no such loop"
      -- `e` onto `acc`, with the calls last, and that it is that
      let rec push (acc e : Expr) : MetaM (Expr × Expr) := do
        let e := norm (← instantiateMVars e)
        unless calls e do
          let r := if e.isAppOf ``List.nil then mkApp2 (mkConst ``List.reverse u) β.appArg! acc else onto acc e
          return (r, ← mkEqRefl r)
        if e.isAppOf f && e.getAppNumArgs == xs.size then
          if e.getAppArgs.any calls then abort
          let r := mkAppN (mkConst n us) (e.getAppArgs.push acc)
          return (r, ← mkEqRefl r)
        if let .letE x ty v b _ := e then
          if calls v then abort
          return ← withLocalDeclD x ty fun y => do
            let (r, p) ← push acc (b.instantiate1 y)
            return (.letE x ty v (r.abstract #[y]) false, (← mkLambdaFVars #[y] p).beta #[v])
        match e.getAppFnArgs with
        | (``List.cons, #[α, x, t]) =>
          if calls x then abort
          conses.modify (· + 1)
          return ← push (mkApp3 (mkConst ``List.cons u) α x acc) t
        | (``HAppend.hAppend, #[_, _, _, _, a, b]) | (``List.append, #[_, a, b]) =>
          if calls a then abort
          conses.modify (· + 1)
          let (r, p) ← push (onto a acc) b
          return (r, ← mkEqTrans (← mkAppM ``Loop.onto_append #[acc, a, b]) p)
        | (``ite, #[_, c, i, a, b]) =>
          if calls c || calls i then abort
          let (a', p) ← push acc a
          let (b', q) ← push acc b
          return (← mkAppOptM ``ite #[β, c, i, a', b'], ← mkAppOptM ``Loop.onto_ite #[none, c, i, acc, a, b, a', b', p, q])
        | (``dite, #[_, c, i, a, b]) =>
          if calls c || calls i then abort
          let arm (p a : Expr) : MetaM (Expr × Expr) := withLocalDeclD `h p fun h => do
            let (r, pf) ← push acc (a.beta #[h])
            return (← mkLambdaFVars #[h] r, ← mkLambdaFVars #[h] pf)
          let (a', p) ← arm c a
          let (b', q) ← arm (mkNot c) b
          return (← mkAppOptM ``dite #[β, c, i, a', b'], ← mkAppOptM ``Loop.onto_dite #[none, c, i, acc, a, a', b, b', p, q])
        | _ => pure ()
        if let some (e', p) ← toSparse? e then
          let (r, q) ← push acc e'
          return (r, ← mkEqTrans (← mkCongrArg (mkApp2 (mkConst ``List.reverseAux u) β.appArg! acc) p) q)
        let .cases app m ctors alts ← view e | abort
        let args := app.getAppArgs
        let some (.ctorInfo cv) := (← getEnv).find? (ctors.headD .anonymous) | abort
        let .const co (_ :: vs) := app.getAppFn | abort
        if calls args[m]! || m != cv.numParams + 1 then abort
        let T ← whnfR (← inferType args[m]!)
        let motive := Expr.lam `x T β .default
        let arms ← (ctors.zip alts).mapM fun (c, alt) => do
          let some (.ctorInfo cv) := (← getEnv).find? c | abort
          forallBoundedTelescope (← inferType alt) cv.numFields fun ys _ => do
            let (r, p) ← push acc (alt.beta ys)
            return (← mkLambdaFVars ys r, ← mkLambdaFVars ys p)
        let ps := args.extract 0 cv.numParams
        let new (y : Expr) : Expr := mkAppN (mkConst co (.succ (u.headD .zero) :: vs)) (ps ++ #[motive, y] ++ (arms.map (·.1)).toArray)
        let goal ← withLocalDeclD `y T fun y => do mkLambdaFVars #[y] (← mkEq (onto acc (mkAppN app.getAppFn (args.set! m y))) (new y))
        return (new args[m]!, mkAppN (mkConst co (.zero :: vs)) (ps ++ #[goal, args[m]!] ++ (arms.map (·.2)).toArray))
      withLocalDeclD `acc β fun acc => do
        let ys := xs.push acc
        addDecl <| .defnDecl { name := n, levelParams := info.levelParams, type := ← mkForallFVars ys β, value := ← mkLambdaFVars ys (onto acc l)
                               hints := .regular 0, safety := .safe }
        let (r', p) ← push acc r
        if (← conses.get) == 0 then abort
        let here := mkAppN (mkConst n us) ys
        let pf ← mkEqTrans (← mkCongrArg (mkApp2 (mkConst ``List.reverseAux u) β.appArg! acc) (mkAppN (mkConst eqn us) xs)) p
        Kernel.addThm { name := n ++ `small_eqn, levelParams := info.levelParams, type := ← mkForallFVars ys (← mkEq here r')
                        value := ← mkLambdaFVars ys pf }
        let nil := mkApp (mkConst ``List.nil u) β.appArg!
        Kernel.addThm { name := n ++ `start, levelParams := info.levelParams
                        type := ← mkForallFVars xs (← mkEq l (mkAppN (mkConst n us) (xs.push nil))), value := ← mkLambdaFVars xs (← mkEqRefl l) }
        return some (n ++ `start)
  catch _ => s.restore; return none

/-- The body of a `for`, `r` of type `β`, with what is done after it (to go on, or to stop) at each of its ends, where it is plain which
of the two it is: no `ForInStep` is made and taken apart again at every turn. And that it is `r`. -/
partial def loopEnds (β r : Expr) : MetaM (Expr × Expr) := do
  let u ← getLevel β
  -- `f e`, for the function `f` of what the body gives (none: `e` itself, before the body), and that it is that
  let rec push (f : Option Expr) (e : Expr) : MetaM (Expr × Expr) := do
    let at_ (e : Expr) : Expr := match f with | some f => f.beta #[e] | none => e
    let stop : MetaM (Expr × Expr) := return (at_ e, ← mkEqRefl (at_ e))
    let e := norm (← instantiateMVars e)
    if let .letE x ty v b _ := e then
      return ← withLocalDeclD x ty fun y => do
        let (r, p) ← push f (b.instantiate1 y)
        return (.letE x ty v (r.abstract #[y]) false, (← mkLambdaFVars #[y] p).beta #[v])
    -- (as `pure` has it)
    let e := (← if f.isSome then toCtor? e else pure none).getD e
    if e.isAppOf ``ForInStep.done || e.isAppOf ``ForInStep.yield then
      let some f := f | return ← stop
      -- (the arms of `ForInStep.casesOn` are its last two arguments)
      let arms := (f.beta #[e]).getAppArgs
      let r := norm ((arms[arms.size - (if e.isAppOf ``ForInStep.done then 2 else 1)]!).beta #[e.appArg!])
      return (r, ← mkEqRefl r)
    match e.getAppFnArgs with
    | (``ite, #[α, c, i, a, b]) =>
      let f' := f.getD (.lam `r β (.bvar 0) .default)
      let (a', p) ← push f a
      let (b', q) ← push f b
      -- (made as they are: Lean's own check of them doesn't unfold every `match`)
      return (mkAppN (mkConst ``ite [u]) #[β, c, i, a', b'], mkAppN (mkConst ``Loop.at_ite) #[α, β, c, i, f', a, b, a', b', p, q])
    | (``dite, #[α, c, i, a, b]) =>
      let f' := f.getD (.lam `r β (.bvar 0) .default)
      let arm (p a : Expr) : MetaM (Expr × Expr) := withLocalDeclD `h p fun h => do
        let (r, pf) ← push f (a.beta #[h])
        return (← mkLambdaFVars #[h] r, ← mkLambdaFVars #[h] pf)
      let (a', p) ← arm c a
      let (b', q) ← arm (mkNot c) b
      return (mkAppN (mkConst ``dite [u]) #[β, c, i, a', b'], mkAppN (mkConst ``Loop.at_dite) #[α, β, c, i, f', a, b, a', b', p, q])
    | _ => pure ()
    if let some (e', p) ← toSparse? e then
      let (r, q) ← push f e'
      let p ← match f with | some f => mkCongrArg f p | none => pure p
      return (r, ← mkEqTrans p q)
    -- (`view` has no rule for a variable, for one)
    let .cases app m ctors alts ← (try view e catch _ => pure (.nat 0)) | return ← stop
    let args := app.getAppArgs
    let some (.ctorInfo cv) := (← getEnv).find? (ctors.headD .anonymous) | return ← stop
    let .const co (_ :: vs) := app.getAppFn | return ← stop
    if m != cv.numParams + 1 then return ← stop
    let T ← whnfR (← inferType args[m]!)
    if f.isNone && cv.induct == ``ForInStep then
      let f := Expr.lam `r T (mkAppN app.getAppFn (args.set! m (.bvar 0))) .default
      return ← push (some f) args[m]!
    let motive := Expr.lam `x T β .default
    let arms ← (ctors.zip alts).mapM fun (c, alt) => do
      let some (.ctorInfo cv) := (← getEnv).find? c | throwError "{c}"
      forallBoundedTelescope (← inferType alt) cv.numFields fun ys _ => do
        let (r, p) ← push f (alt.beta ys)
        return (← mkLambdaFVars ys r, ← mkLambdaFVars ys p)
    let ps := args.extract 0 cv.numParams
    let new (y : Expr) : Expr := mkAppN (mkConst co (u :: vs)) (ps ++ #[motive, y] ++ (arms.map (·.1)).toArray)
    let goal ← withLocalDeclD `y T fun y => do mkLambdaFVars #[y] (← mkEq (at_ (mkAppN app.getAppFn (args.set! m y))) (new y))
    return (new args[m]!, mkAppN (mkConst co (.zero :: vs)) (ps ++ #[goal, args[m]!] ++ (arms.map (·.2)).toArray))
  push none r
/-- `r` as `loopEnds` has it, and the equation `thm` (of `r`) with that. None where it can't be done: then the loop stays as it is. -/
partial def loopEnds? (xs : Array Expr) (β r thm : Expr) : MetaM (Option (Expr × Expr)) := do
  let s ← saveState
  try
    let (r, p) ← loopEnds β r
    let thm ← instantiateMVars (← mkEqTrans thm p)
    -- (Lean's own check doesn't unfold a `match` to see that it is the one that `view` gives; its kernel does)
    if let .error e := Lean.Kernel.check (← getEnv) (← getLCtx) thm then throwError e.toMessageData (← getOptions)
    return some (r, ← mkLambdaFVars xs thm)
  catch err => smallLog s!"a loop stays as it is: {← err.toMessageData.toString}"; s.restore; return none

/-- Whether nothing is left to do after `call` wherever `e` has it: such a function is a loop as it is, and one that can stop early. -/
partial def callsLast (call e : Expr) : MetaM Bool := do
  let has (e : Expr) : Bool := (e.find? (· == call)).isSome
  let e := norm e
  if e == call || !has e then return true
  if let .letE x t v b _ := e then return !has v && (← withLocalDeclD x t fun y => callsLast call (b.instantiate1 y))
  match e.getAppFnArgs with
  | (``or, #[a, b]) | (``and, #[a, b]) => return !has a && (← callsLast call b)
  | (``ite, #[_, c, i, a, b]) => return !has c && !has i && (← callsLast call a) && (← callsLast call b)
  | (``dite, #[_, c, i, a, b]) =>
    return !has c && !has i && (← [a, b].allM fun f => lambdaTelescope f fun _ b => callsLast call b)
  | _ => pure ()
  if let some (e', _) ← toSparse? e then return ← callsLast call e'
  let .cases app m _ alts ← view e | return false
  return !has app.getAppArgs[m]! && (← alts.allM fun f => lambdaTelescope f fun _ b => callsLast call b)

/-- If `f`'s equation is a foldr over its list argument (nil case, and
one cons case whose only recursive call is on the tail with every
other argument unchanged), rewrite it to `List.foldr` and return the
new right-hand side with a proof of the new equation, by
`Loop.foldr_of_eq` instantiated at this function (the two equations
are the original equation at `[]` and at `x :: xs`). -/
partial def tryFoldr (f : Name) (eqn0 : Name) (all caps ys : Array Expr) (resultTy : Expr) (rhs : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let rhsN := norm rhs
  let .cases app m ctors alts := ← view rhsN | return none
  unless ctors.length == 2 && ctors[0]! == ``List.nil && ctors[1]! == ``List.cons do return none
  let scrut := app.getAppArgs[m]!
  unless scrut.isFVar do return none
  let some li := all.toList.findIdx? (fun a => a.isFVar && a.fvarId! == scrut.fvarId!) | return none
  if li < caps.size then return none
  let listTy ← inferType scrut
  unless listTy.isAppOf ``List do return none
  let elemTy := listTy.getAppArgs[0]!
  let nilBody ← forallBoundedTelescope (← inferType alts[0]!) (0 : Nat) fun ys0 _ => pure (norm (alts[0]!.beta ys0))
  forallBoundedTelescope (← inferType alts[1]!) (2 : Nat) fun ys2 _ => do
    let xF := ys2[0]!
    let xsF := ys2[1]!
    let consBody := norm (← Core.betaReduce (alts[1]!.beta ys2))
    let selfApps := (collectAppsB (fun e => e.isApp && e.getAppFn.constName? == some f) consBody).filter (fun e => e.getAppArgs.size == all.size)
    let badSelf := (collectAppsB (fun e => e.isApp && e.getAppFn.constName? == some f) consBody).any (fun e => e.getAppArgs.size != all.size && selfApps.all (fun s => (collectAppsB (· == e) s).isEmpty))
    if badSelf || selfApps.isEmpty || selfApps.any (· != selfApps[0]!) then return none
    -- a foldr runs its step from the last element to the first, and a recursion runs it from the first: a call
    -- of a host function in the step would be made in the reverse order (and Lean's order is the recursion's)
    if hasHostCall consBody then return none
    let S := selfApps[0]!
    let sargs := S.getAppArgs
    unless sargs[li]!.isFVar && sargs[li]!.fvarId! == xsF.fvarId! do return none
    for j in [0:all.size] do
      if j != li then unless sargs[j]! == all[j]! do return none
    if ← callsLast S consBody then return none
    if (collectAppsB (fun e => e.isFVar && e.fvarId! == xsF.fvarId!) consBody).length != selfApps.length then return none
    if (collectAppsB (fun e => e.isApp && e.getAppFn.constName? == some f) nilBody).any (fun _ => true) then return none
    -- the equation theorem, applied to chosen arguments
    let k ← forallTelescope (← inferType (← mkConstWithFreshMVarLevels eqn0)) fun zs _ => return min zs.size all.size
    let eqnAppFor (args : List Expr) : MetaM Expr := do
      let mut t ← mkAppOptM eqn0 (((args.extract 0 k).map some).toArray)
      for a in args.extract k all.size do t ← mkCongrFun t a
      return t
    let othersIdx := (List.range all.size).filter (· != li)
    let otherTys ← othersIdx.mapM fun j => inferType all[j]!
    let γT := prodTyB otherTys
    let packVal ← packValB (othersIdx.map (all[·]!))
    let insertArgs (lv : Expr) (other : Nat → Expr) : List Expr :=
      all.toList.zipIdx.map fun (_, j) => if j == li then lv else other j
    -- f̂, ĝ, b̂ over the packed others
    let (fHat, gHat, bHat) ← withLocalDeclD `l listTy fun lF => withLocalDeclD `p γT fun pF => do
      let proj (j : Nat) : Expr := projOfB pF othersIdx.length (othersIdx.idxOf j)
      let fApp ← mkAppOptM f (((insertArgs lF proj).map some).toArray)
      let bBody := othersIdx.foldl (fun e j => e.replaceFVarId all[j]!.fvarId! (proj j)) nilBody
      withLocalDeclD `x elemTy fun xF2 => withLocalDeclD `acc resultTy fun accF => do
        let step1 := replSubB S accF consBody
        let step2 := step1.replaceFVarId xF.fvarId! xF2
        let step3 := othersIdx.foldl (fun e j => e.replaceFVarId all[j]!.fvarId! (proj j)) step2
        let fH := ← mkLambdaFVars #[lF, pF] fApp
        let bH := ← mkLambdaFVars #[pF] bBody
        let gH := ← mkLambdaFVars #[xF2, pF, accF] step3
        return (fH, gH, bH)
    -- the two equations, from the original equation at [] and x :: xs
    let (hnil, hcons) ← withLocalDeclD `p γT fun pF => withLocalDeclD `x elemTy fun xF2 => withLocalDeclD `xs listTy fun xsF2 => do
      let proj (j : Nat) : Expr := projOfB pF othersIdx.length (othersIdx.idxOf j)
      let nilApp := mkApp (mkConst ``List.nil [0]) elemTy
      let consApp := mkAppN (mkConst ``List.cons [0]) #[elemTy, xF2, xsF2]
      let h1 ← eqnAppFor (insertArgs nilApp proj)
      let h2 ← eqnAppFor (insertArgs consApp proj)
      let hn ← mkLambdaFVars #[pF] h1
      -- (in the form that `gHat` has: a match on a part of `x` is that by the kernel's rules, and takes Lean's unifier too long to see)
      let want ← mkEq (mkAppN fHat #[consApp, pF]) (mkAppN gHat #[xF2, pF, mkAppN fHat #[xsF2, pF]])
      let same := (Kernel.isDefEq (← getEnv) (← getLCtx) (← instantiateMVars (← inferType h2)) want).toOption.getD false
      let hc ← mkLambdaFVars #[xF2, xsF2, pF] (← if same then mkExpectedTypeHint h2 want else pure h2)
      return (hn, hc)
    let key ← mkAppM ``Leanto.Core.Loop.foldr_of_eq #[gHat, bHat, fHat, hnil, hcons]
    let eqnNew ← mkLambdaFVars (caps ++ ys) (mkAppN key #[all[li]!, packVal])
    let rhsNew ← withLocalDeclD `x elemTy fun xF2 => withLocalDeclD `acc resultTy fun accF => do
      let stepLam ← mkLambdaFVars #[xF2, accF] (mkAppN gHat #[xF2, packVal, accF])
      let bApp := mkApp bHat packVal
      mkAppM ``List.foldr #[stepLam, bApp, all[li]!]
    return some (rhsNew, eqnNew)

/-- The type of `a` is a function type: a Pi type that is not a Prop. -/
partial def funTy (a : Expr) : MetaM Bool := do
  let t ← whnf (← inferType a)
  return t.isForall && !(← isProp t)

/-- A function argument that can be specialised to: a definition, whole or
partly applied (constructors and projections included), a lambda, or a field
access (refused in the body when the record is only a variable). A variable,
a choice, or a match that picks the function is not known. -/
partial def knownFun? (a : Expr) : MetaM Bool := do
  let a := norm (← zeta a)
  let h := a.getAppFn
  if h.isLambda then return true
  if h.isConst then
    let c := h.constName!
    return !(c == ``ite || c == ``dite || isCasesOnRecursor (← getEnv) c)
  return a.isProj

/-- The names in a known function, for a specialisation's copy name: its head
definition, a lambda's marker, and the definitions and literals inside it. -/
partial def funParts : Expr → List String
  | .app a b => funParts a ++ funParts b
  | .lam _ _ b _ => "lambda" :: funParts b
  | .letE _ _ v b _ => funParts v ++ funParts b
  | .proj _ _ s => funParts s
  | .mdata _ s => funParts s
  | .const c _ => [clean c]
  | .lit (.natVal n) => [toString n]
  | .lit (.strVal s) => [clean (Name.mkSimple s)]
  | _ => []

/-- `s` occurs in `e`. -/
partial def containsSub (s : Expr) : Expr → Bool
  | e => if e == s then true else match e with
    | .app a b => containsSub s a || containsSub s b
    | .lam _ t b _ => containsSub s t || containsSub s b
    | .letE _ t v b _ => containsSub s t || containsSub s v || containsSub s b
    | .proj _ _ x => containsSub s x
    | .mdata _ x => containsSub s x
    | _ => false

/-- The core function of `f` at static arguments `st`, translating it if it is new. -/
partial def fnFor (f : Name) (st : Array (Option Expr)) (caps dyn : Array Expr) : M String := do
  -- across models, only public operations: a caller in one model reaching a
  -- non-public declaration of another is refused, by name and place. Within
  -- a model, and into shared helpers, anything goes.
  let caller := (← get).stack.head?.map (·.1)
  match caller, Leanto.declModel (← getEnv) f with
  | some c, some cm =>
    match Leanto.declModel (← getEnv) c with
    | some km =>
      if km != cm && !Leanto.isPublic (← getEnv) f && !(← modelMachinery (← getEnv) f) then
        throwError "{c} calls {f}, which is not part of {cm}'s public API ({Leanto.modelWhy c cm})"
    | none => pure ()
  | _, _ => pure ()
  for (f', st', g, _, _) in (← get).stack do
    if f == f' then
      if ← sameStatic st st' then
        modify fun s => { s with recs := s.recs.insert g.toName }
        return g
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
  let ancestors := (← get).stack.filter (·.1 == f)
  unless ancestors.isEmpty do
    for i in [0:st.size] do
      match st[i]? with
      | some (some x) =>
        if ← funTy x then
          let ys ← ancestors.filterMapM fun (_, st', _, _, _) => pure ((st'[i]?).bind fun o => o)
          let params := ancestors.flatMap fun (_, _, _, caps, dyn) => caps.toList ++ dyn.toList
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
    for (f', st', g) in (← get).shared do
      -- no definitions unfolded: that two long functions differ can take forever to find out, and a miss costs one more helper
      if f == f' then if ← withReducibleAndInstances (sameStatic st st') then return g
  -- a library function without a function argument is shared, so it isn't named after its first user
  let noFun ← st.allM fun a => do match a with
    | some a => return !(← whnf (← inferType a)).isForall
    | none => return true
  let outer := (← get).stack.map (·.2.2.1)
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
  if closed then modify fun s => { s with shared := (f, st, g) :: s.shared }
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
    modify fun s => { s with stack := (f, st, g, caps, ys) :: s.stack }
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

/-! ## The proof -/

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
    let pf ← Term.elabTermEnsuringType (← `(by first | decreasing_tactic | (simp at *; omega) | omega | (simp [Smaller.reverse, Smaller.toList, Smaller.toArray] at * <;> omega) | (simp_all [Smaller.toList, Smaller.pair] <;> omega) | (subst_vars; simp; done) | (subst_vars; simp; omega) | (simp_all; done) | (simp_all; omega))) t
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
    return ← prove c ρ t (← nameFirst e as[i]!)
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
      if ← isDefEq t want then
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
  return (← go.run { forms, outside, roots := fs }).2

def translate (f : Name) : MetaM St := translateAll [f]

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
      let (pf, gty, μs) ← withCurrHeartbeats do together c group
      let n := base ++ .mkSimple s!"{fn.name}_together"
      withOptions (Elab.async.set · false) do
        withCurrHeartbeats do Kernel.addThm { name := n, levelParams := [], type := ← mkForallFVars #[o] gty, value := ← mkLambdaFVars #[o] pf }
      for g in group do joint := joint.insert g.name (n, group, μs)
    let pf ← withCurrHeartbeats do instantiateMVars (← match joint[fn.name]? with
      | some (n, group, μs) => oneOf c (mkApp (mkConst n) o) group μs (group.findIdx (·.name == fn.name))
      | none => proveFn c fn)
    let t1 ← IO.monoMsNow
    smallLog s!"{fn.name}: made in {t1 - t0} ms"
    let n := base ++ fn.name.toName
    -- checked now, so that nothing is reported proved before the kernel has accepted it
    withOptions (Elab.async.set · false) do
      withCurrHeartbeats do Kernel.addThm { name := n, levelParams := [], type := ← mkForallFVars #[o] ty, value := ← mkLambdaFVars #[o] pf }
    smallLog s!"{fn.name}: checked in {(← IO.monoMsNow) - t1} ms"
    c := { c with thms := c.thms.insert fn.name (.inl (mkApp (mkConst n) o)) }
    if let some a ← Kernel.badAxiom seen n then throwError "{n} depends on {a}"
    if log then logInfo m!"proved {n}\n  {ty}\n  axioms: {(← collectAxioms n).toList}"

/-- `#small f`: translate `f` and prove the translation. -/
elab "#small " id:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverloadWithInfo id
  proveAll (f ++ `small) (← translate f) true

end Leanto.Frontend
