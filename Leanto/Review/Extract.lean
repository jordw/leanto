import Lean
import Leanto.Specs
import Leanto.Review.IR

/-!
# `leanto review`: from an elaborated proposition to the IR

`Extract.review` reads the *elaborated* `Expr` of a spec's statement, never
its source text. Rules:

* a constructor is produced only for a shape whose meaning is exactly the
  constructor's; every other subterm and subproposition is kept as Lean
  (`Term.lean`, `Form.lean`), pretty-printed in place. Nothing is dropped;
* implicit and instance arguments are left out only when they are types the
  explicit arguments determine (or proofs, which a function cannot depend on);
  any other implicit argument sends the term to Lean;
* `Nat` and `Int` arithmetic and comparison are read only when the types are
  exactly `Nat` / `Int` and every instance comes from Lean's own libraries
  (a user instance is never read as ordinary arithmetic);
* `Nat` subtraction, division and remainder get their own constructors
  (`Arith.natSub`, …) and are never read as ordinary minus or divide; `Int`
  division is kept as Lean;
* a `Bool` stated true or false (`t = true`) is read through `&&`, `||`, `!`,
  `decide`, so a `Bool` and a `Prop` read differently.
-/

namespace Leanto.Review.Extract

open Lean Meta

structure Ctx where
  /-- Display names of the variables in scope, outermost first. -/
  scope : Array String := #[]
  /-- The vocabulary of a function, if one was declared. -/
  vocab : Name → Option VocabEntry := fun _ => none
  /-- How each constant is shown. -/
  shown : Std.HashMap Name String := {}
  /-- Notes for the reader (a shadowed name shown under another). -/
  notes : IO.Ref (Array String)
  /-- Spec definitions unfolded on the way here. -/
  unfolded : List Name := []

abbrev M := ReaderT Ctx MetaM

def coreRoots : List Name := [`Init, `Std, `Lean]

/-- Whether `c` is declared in Lean's own libraries. -/
def isCoreConst (c : Name) : M Bool := do
  let env ← getEnv
  match env.getModuleIdxFor? c with
  | some i => return coreRoots.contains (env.header.moduleNames[i.toNat]!).getRoot
  | none => return false

/-- An instance built only from Lean's own libraries: every constant it is
applied to is Lean's own, except that types (`List MyType`) may be anyone's
(`List`'s membership is the same instance for every element type). A local
instance, or an instance argument of the user's, is not. -/
partial def isCoreInst (inst : Expr) : M Bool := do
  if inst.hasMVar then return false
  match inst.consumeMData with
  | .lit _ => return true
  | .const c _ => isCoreConst c
  | .app .. =>
    let f := inst.getAppFn
    let some c := f.constName? | return false
    unless ← isCoreConst c do return false
    for a in inst.getAppArgs do
      let ty ← whnfR (← inferType a)
      if ty.isSort then continue
      unless ← isCoreInst a do return false
    return true
  | _ => return false

/-- A type with reducible definitions unfolded (`abbrev Term := Nat`). -/
def reduceTy (t : Expr) : M Expr := do whnfR (← instantiateMVars t)

/-- `e` as one line of Lean. -/
def ppS (e : Expr) : M String := do
  let f ← ppExpr e
  -- a line break and the indentation after it become one space, but only
  -- outside string and character literals: `"a  b"` keeps both spaces
  let cs := (f.pretty 100000).toList.toArray
  let mut out := ""
  let mut i := 0
  let mut inStr := false
  while i < cs.size do
    let c := cs[i]!
    if inStr then
      out := out.push c
      if c == '\\' && i + 1 < cs.size then out := out.push cs[i+1]!; i := i + 2; continue
      if c == '"' then inStr := false
      i := i + 1
    else if c == '"' then
      inStr := true; out := out.push c; i := i + 1
    else if c == '\'' && (i == 0 || [' ', '(', '[', '{', ',', '⟨'].contains cs[i-1]!) then
      -- a character literal: 'x' or '\x...' up to its closing quote
      out := out.push c; i := i + 1
      while i < cs.size do
        let d := cs[i]!
        out := out.push d; i := i + 1
        if d == '\\' && i < cs.size then out := out.push cs[i]!; i := i + 1
        else if d == '\'' then break
    else if c == '\n' then
      i := i + 1
      while i < cs.size && cs[i]! == ' ' do i := i + 1
      unless out.endsWith " " do out := out.push ' '
    else
      out := out.push c; i := i + 1
  return out.trimAscii.toString

def userName (n : Name) : String :=
  match privateToUserName? n with
  | some u => u.toString
  | none => n.toString

/-- The name a constant is shown under. -/
def showConst (c : Name) : M String := do
  match (← read).shown[c]? with
  | some s => return s
  | none => return userName c

/-- A fresh display name for a binder `n` (shadowing is made visible by a
subscript and noted). -/
def freshName (n : Name) : M String := do
  let base0 := n.eraseMacroScopes.toString
  let base := if base0.isEmpty || n.eraseMacroScopes.isAnonymous then "x" else base0
  let scope := (← read).scope
  if !scope.contains base then return base
  let mut i := 2
  while scope.contains (base ++ (Nat.toSubscriptString i)) do i := i + 1
  let fresh := base ++ Nat.toSubscriptString i
  (← read).notes.modify fun ns =>
    let note := s!"the Lean statement uses the name {base} for more than one variable; the inner one is shown as {fresh}"
    if ns.contains note then ns else ns.push note
  return fresh

def withScopeName (s : String) (k : M α) : M α :=
  withReader (fun c => { c with scope := c.scope.push s }) k

/-! ## Types -/

partial def tyOf (e : Expr) : M Ty := do
  let e := (← instantiateMVars e).consumeMData
  match e with
  | .const ``Nat _ => return .nat
  | .const ``Int _ => return .int
  | .const ``Bool _ => return .bool
  | .const ``String _ => return .string
  | .const ``Char _ => return .char
  | .sort .zero => return .prop
  | .sort _ => return .sort
  | .fvar id => return .named (← id.getUserName).toString
  | .app (.const ``List _) a => return .list (← tyOf a)
  | .app (.const ``Option _) a => return .option (← tyOf a)
  | .app (.app (.const ``Prod _) a) b => return .prod (← tyOf a) (← tyOf b)
  | .app (.const ``Fin _) n => return .fin (← ppS n)
  | .const c _ => return .named (← showConst c)
  | _ => return .lean (← ppS e)

/-! ## Terms -/

/-- Whether `t` is `Nat` / `Int`. -/
def isNatTy (t : Expr) : Bool := t.consumeMData.isConstOf ``Nat
def isIntTy (t : Expr) : Bool := t.consumeMData.isConstOf ``Int
def isNumTy (t : Expr) : Bool := isNatTy t || isIntTy t

/-- Types whose order is the numeric order and whose `≤` is Lean's core one. -/
def isOrderedTy (t : Expr) : Bool :=
  match t.consumeMData with
  | .const c _ => [``Nat, ``Int, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize].contains c
  | .app (.const ``Fin _) _ => true
  | _ => false

/-- The parameters of constant `c`'s type that are explicit and not proofs. -/
def explicitParamNames (c : Name) : M (Array String) := do
  let some ci := (← getEnv).find? c | return #[]
  forallTelescope ci.type fun xs _ => do
    let mut out := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.binderInfo == .default && !(← isProp d.type) then
        out := out.push (if d.userName.hasMacroScopes then "" else d.userName.toString)
    return out

def mkFn (shown : String) (c : Name) : M Fn := do
  return { shown, const := c, paramNames := ← explicitParamNames c, vocab := (← read).vocab c }

/-- The arguments of an application that a reader needs, or `none` when an
implicit argument is not a type the explicit arguments determine. -/
def explicitArgs (f : Expr) (args : Array Expr) : M (Option (Array Expr)) := do
  let info ← getFunInfoNArgs f args.size
  let mut keep : Array Expr := #[]
  let mut implicits : Array Expr := #[]
  for h : i in [0:args.size] do
    let a := args[i]
    match info.paramInfo[i]? with
    | some p =>
      if p.isInstImplicit then continue
      if p.isProp then continue
      if p.binderInfo == .implicit || p.binderInfo == .strictImplicit then
        implicits := implicits.push a
      else keep := keep.push a
    | none =>
      if ← isProof a then continue
      keep := keep.push a
  -- implicit arguments: a type is left out (it is only an annotation); any
  -- other implicit argument must be fixed by an explicit one, or the term is kept as Lean
  for a in implicits do
    let aty ← whnfR (← inferType a)
    if aty.isSort then continue
    let mut determined := false
    for k in keep do
      let kty ← inferType k
      if (kty.find? (· == a)).isSome then determined := true; break
    unless determined do return none
  return some keep

/-- A subterm kept as Lean. -/
def leanTerm (e : Expr) : M Term := return .lean (← ppS e)

partial def toTerm (e : Expr) : M Term := do
  let e := (← instantiateMVars e).consumeMData
  match e with
  | .fvar id => return .var (← id.getUserName).toString
  | .lit (.natVal n) => return .natLit n
  | .lit (.strVal s) => return .strLit s
  | .const ``Bool.true _ => return .boolLit true
  | .const ``Bool.false _ => return .boolLit false
  | .letE _ _ v b _ => toTerm (b.instantiate1 v)
  | .proj S i x =>
    match (getStructureFields (← getEnv) S)[i]? with
    | some f => return .field (← toTerm x) f.toString
    | none => leanTerm e
  | .app .. | .const .. =>
    let e := e.headBeta
    let f := e.getAppFn
    let args := e.getAppArgs
    let some c := f.constName? | termApp e f args
    match c, args with
    | ``OfNat.ofNat, #[α, n, inst] =>
      match n.consumeMData, (← reduceTy α) with
      | .lit (.natVal v), α =>
        -- only `Nat` and `Int`: a literal of `UInt8` or `Fin n` wraps around
        if isNumTy α && (← isCoreInst inst) then return .natLit v
        else leanTerm e
      | _, _ => leanTerm e
    | ``HAdd.hAdd, #[α0, β0, γ0, inst, a, b] =>
      let α ← reduceTy α0; let β ← reduceTy β0; let γ ← reduceTy γ0
      arith .add α β γ inst a b e
    | ``HMul.hMul, #[α0, β0, γ0, inst, a, b] =>
      let α ← reduceTy α0; let β ← reduceTy β0; let γ ← reduceTy γ0
      arith .mul α β γ inst a b e
    | ``HSub.hSub, #[α0, β0, γ0, inst, a, b] =>
      let α ← reduceTy α0; let β ← reduceTy β0; let γ ← reduceTy γ0
      if isNatTy α then arith .natSub α β γ inst a b e
      else if isIntTy α then arith .intSub α β γ inst a b e
      else leanTerm e
    | ``HDiv.hDiv, #[α0, β0, γ0, inst, a, b] =>
      let α ← reduceTy α0; let β ← reduceTy β0; let γ ← reduceTy γ0
      if isNatTy α then arith .natDiv α β γ inst a b e else leanTerm e
    | ``HMod.hMod, #[α0, β0, γ0, inst, a, b] =>
      let α ← reduceTy α0; let β ← reduceTy β0; let γ ← reduceTy γ0
      if isNatTy α then arith .natMod α β γ inst a b e else leanTerm e
    | ``HPow.hPow, #[α0, β0, γ0, inst, a, b] =>
      let α ← reduceTy α0; let β ← reduceTy β0; let γ ← reduceTy γ0
      if isNumTy α && isNatTy β && isNumTy γ && α == γ && (← isCoreInst inst) then
        return .arith .pow (← toTerm a) (← toTerm b)
      else leanTerm e
    | ``HAppend.hAppend, #[α0, β0, γ0, inst, a, b] =>
      let α ← reduceTy α0; let β ← reduceTy β0; let γ ← reduceTy γ0
      let seq := α.isConstOf ``String || α.getAppFn.isConstOf ``List
      if seq && α == β && β == γ && (← isCoreInst inst) then
        return .arith .append (← toTerm a) (← toTerm b)
      else leanTerm e
    | ``Neg.neg, #[α0, inst, a] =>
      let α ← reduceTy α0
      if isIntTy α && (← isCoreInst inst) then return .neg (← toTerm a) else leanTerm e
    | ``Nat.cast, #[α0, inst, a] =>
      let α ← reduceTy α0
      if isIntTy α && (← isCoreInst inst) then return .natToInt (← toTerm a) else leanTerm e
    | ``NatCast.natCast, #[α0, inst, a] =>
      let α ← reduceTy α0
      if isIntTy α && (← isCoreInst inst) then return .natToInt (← toTerm a) else leanTerm e
    | ``Char.ofNat, #[n] =>
      -- a character literal such as ','
      let v? : Option Nat := match n.consumeMData with
        | .lit (.natVal v) => some v
        | n => match n.getAppFnArgs with
          | (``OfNat.ofNat, #[_, k, _]) => (match k.consumeMData with | .lit (.natVal v) => some v | _ => none)
          | _ => none
      match v? with
      | some v => return .charLit (Char.ofNat v)
      | none => leanTerm e
    | ``Prod.mk, #[_, _, a, b] => return .pair (← toTerm a) (← toTerm b)
    | ``Int.ofNat, #[a] => return .natToInt (← toTerm a)
    | ``Int.toNat, #[a] => return .intToNat (← toTerm a)
    | ``Nat.succ, #[a] => return .arith .add (← toTerm a) (.natLit 1)
    | ``List.nil, #[_] => return .listLit #[]
    | ``List.cons, #[_, _, _] =>
      match ← listItems e with
      | some xs => return .listLit (← xs.mapM toTerm)
      | none =>
        -- `a :: rest`, `rest` not a literal
        match e.getAppArgs with
        | #[_, h, t] => return .arith .cons (← toTerm h) (← toTerm t)
        | _ => leanTerm e
    | _, _ =>
      -- logic on Bool, conditionals, matches and recursors read as Lean
      let n := c.eraseMacroScopes
      if [``and, ``or, ``not, ``Bool.and, ``Bool.or, ``Bool.not, ``Bool.xor, ``xor, ``decide, ``Decidable.decide, ``ite, ``dite,
          ``cond, ``BEq.beq, ``bne, ``bne].contains n
         || n.isInternalDetail || (n.components.getLast?.map (fun l => l == `rec || l == `casesOn || l == `recOn || l == `brecOn)).getD false
         || (← isMatcher c) then
        leanTerm e
      else if let some info := (← getEnv).getProjectionFnInfo? c then
        -- a class method (`++`, `default`, …) is an operator whose meaning
        -- depends on the instance: kept as Lean
        if info.fromClass then leanTerm e
        else if args.size == info.numParams + 1 then
          return .field (← toTerm args[info.numParams]!) (c.components.getLast!).toString
        else termApp e f args
      else termApp e f args
  | _ => leanTerm e
where
  arith (op : Arith) (α β γ inst a b e : Expr) : M Term := do
    if α == β && β == γ && isNumTy α && (← isCoreInst inst) then
      return .arith op (← toTerm a) (← toTerm b)
    else leanTerm e
  /-- The elements of a list literal `a :: b :: []`. -/
  listItems (e : Expr) : M (Option (Array Expr)) := do
    let mut out := #[]
    let mut cur := e.consumeMData
    while true do
      match cur.getAppFnArgs with
      | (``List.cons, #[_, h, t]) => out := out.push h; cur := t.consumeMData
      | (``List.nil, #[_]) => return some out
      | _ => return none
    return none
  /-- A function (constant or variable) applied to its explicit arguments. -/
  termApp (e f : Expr) (args : Array Expr) : M Term := do
    let some keep ← explicitArgs f args | leanTerm e
    let fn ← match f with
      | .const c _ => mkFn (← showConst c) c
      | .fvar id => pure { shown := (← id.getUserName).toString, const := .anonymous }
      | _ => return ← leanTerm e
    let ts ← keep.mapM toTerm
    -- vocabulary applies only when every explicit argument is present
    let fn := match fn.vocab with
      | some _ => if fn.paramNames.size == ts.size then fn else { fn with vocab := none }
      | none => fn
    return .app fn ts

/-! ## Propositions -/

def cmpOf (c : Name) : Option Cmp :=
  if c == ``LE.le then some .le else if c == ``LT.lt then some .lt
  else if c == ``GE.ge then some .ge else if c == ``GT.gt then some .gt else none

/-- Negation, keeping a `Bool` statement a `Bool` statement. -/
def negate : Form → Form
  | .boolIs t b => .boolIs t !b
  | .cmp .eq a b => .cmp .ne a b
  | .cmp .ne a b => .cmp .eq a b
  | .not f => f
  | f => .not f

mutual
/-- `t = val` for a `Bool` term `t`. -/
partial def boolForm (t : Expr) (val : Bool) : M Form := do
  let t := (← instantiateMVars t).consumeMData
  let lit (b : Bool) : Form := if b == val then .tru else .fls
  match t.getAppFnArgs with
  | (``Bool.true, #[]) => return lit true
  | (``Bool.false, #[]) => return lit false
  | (``and, #[a, b]) =>
    let fa ← boolForm a val; let fb ← boolForm b val
    return if val then .and fa fb else .or fa fb
  | (``or, #[a, b]) =>
    let fa ← boolForm a val; let fb ← boolForm b val
    return if val then .or fa fb else .and fa fb
  | (``not, #[a]) => boolForm a !val
  | (``Decidable.decide, #[p, _]) =>
    let f ← toForm p
    return if val then f else negate f
  | (``BEq.beq, #[α0, inst, a, b]) =>
    let α ← reduceTy α0
    if (isNumTy α || α.consumeMData.isConstOf ``Bool || α.consumeMData.isConstOf ``String) && (← isCoreInst inst) then
      return .cmp (if val then .eq else .ne) (← toTerm a) (← toTerm b)
    else return .boolIs (← toTerm t) val
  | (``bne, #[α0, inst, a, b]) =>
    let α ← reduceTy α0
    if (isNumTy α || α.consumeMData.isConstOf ``Bool || α.consumeMData.isConstOf ``String) && (← isCoreInst inst) then
      return .cmp (if val then .ne else .eq) (← toTerm a) (← toTerm b)
    else return .boolIs (← toTerm t) val
  | (``Nat.ble, #[a, b]) =>
    let f := Form.cmp .le (← toTerm a) (← toTerm b)
    return if val then f else negate f
  | (``Nat.blt, #[a, b]) =>
    let f := Form.cmp .lt (← toTerm a) (← toTerm b)
    return if val then f else negate f
  | (``Nat.beq, #[a, b]) =>
    return .cmp (if val then .eq else .ne) (← toTerm a) (← toTerm b)
  | _ => return .boolIs (← toTerm t) val

partial def toForm (e : Expr) : M Form := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  match e with
  | .letE _ _ v b _ => toForm (b.instantiate1 v)
  | .forallE n d b bi =>
    if bi.isInstImplicit then
      let ty ← tyOf d
      let nm ← freshName n
      withLocalDecl (.mkSimple nm) bi d fun x => do
        withScopeName nm do return .all { name := nm, ty } (← toForm (b.instantiate1 x))
    else if ← isProp d then
      let hyp ← toForm d
      let used := b.hasLooseBVar 0
      let nm ← if used then freshName n else pure ""
      withLocalDecl (.mkSimple (if used then nm else "_h")) bi d fun h => do
        let body := b.instantiate1 h
        let hypName := if used && body.containsFVar h.fvarId! then some nm else none
        let r ← (if used then withScopeName nm else id) (toForm body)
        -- `P → False` is `¬P`
        match r with
        | .fls => if hypName.isNone then return negate hyp else return .imp hypName hyp r
        | _ => return .imp hypName hyp r
    else
      let ty ← tyOf d
      let nm ← freshName n
      withLocalDecl (.mkSimple nm) bi d fun x => do
        withScopeName nm do return .all { name := nm, ty } (← toForm (b.instantiate1 x))
  | .const ``True _ => return .tru
  | .const ``False _ => return .fls
  | .app .. | .const .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let lean : M Form := return .lean (← ppS e)
    let some c := f.constName? | predApp e f args
    match c, args with
    | ``And, #[a, b] => return .and (← toForm a) (← toForm b)
    | ``Or, #[a, b] => return .or (← toForm a) (← toForm b)
    | ``Iff, #[a, b] => return .iff (← toForm a) (← toForm b)
    | ``Not, #[a] => return negate (← toForm a)
    | ``Ne, #[α0, a, b] =>
      let α ← reduceTy α0
      if α.consumeMData.isConstOf ``Bool then
        -- `a ≠ true` is `a = false`
        match (← whnfR b).constName?, (← whnfR a).constName? with
        | some ``Bool.true, _ => boolForm a false
        | some ``Bool.false, _ => boolForm a true
        | _, some ``Bool.true => boolForm b false
        | _, some ``Bool.false => boolForm b true
        | _, _ => return .cmp .ne (← toTerm a) (← toTerm b)
      else return .cmp .ne (← toTerm a) (← toTerm b)
    | ``Eq, #[α0, a, b] =>
      let α ← reduceTy α0
      if α.consumeMData.isConstOf ``Bool then
        match b.consumeMData.constName?, a.consumeMData.constName? with
        | some ``Bool.true, _ => boolForm a true
        | some ``Bool.false, _ => boolForm a false
        | _, some ``Bool.true => boolForm b true
        | _, some ``Bool.false => boolForm b false
        | _, _ => return .cmp .eq (← toTerm a) (← toTerm b)
      else return .cmp .eq (← toTerm a) (← toTerm b)
    | ``Exists, #[_, p] =>
      match p.consumeMData with
      | .lam n d b bi =>
        if ← isProp d then lean else
        let ty ← tyOf d
        let nm ← freshName n
        let outer := (← read).scope
        withLocalDecl (.mkSimple nm) bi d fun x => do
          withScopeName nm do return .ex { name := nm, ty } outer (← toForm (b.instantiate1 x))
      | _ => lean
    | ``Membership.mem, #[_, _, inst, coll, a] =>
      if ← isCoreInst inst then return .mem (← toTerm a) (← toTerm coll) else lean
    | c, #[α0, inst, a, b] =>
      let α ← reduceTy α0
      match cmpOf c with
      | some op =>
        if isOrderedTy α && (← isCoreInst inst) then return .cmp op (← toTerm a) (← toTerm b)
        else lean
      | none => predApp e f args
    | c, #[] =>
      -- a spec defined in terms of another spec: read through it
      let env ← getEnv
      if Leanto.Specs.isSpecName c && !(← read).unfolded.contains c && (← read).unfolded.length < 8 then
        if let some (.defnInfo d) := env.find? c then
          (← read).notes.modify fun ns =>
            let note := s!"reads through the spec {userName c}"
            if ns.contains note then ns else ns.push note
          return ← withReader (fun ctx => { ctx with unfolded := c :: ctx.unfolded }) (toForm d.value)
      predApp e f args
    | _, _ => predApp e f args
  | _ => return .lean (← ppS e)
where
  /-- A predicate (`Prop`-valued function) applied to its arguments. -/
  predApp (e f : Expr) (args : Array Expr) : M Form := do
    let lean : M Form := return .lean (← ppS e)
    match f with
    | .const c _ =>
      if (← isMatcher c) || [``ite, ``dite].contains c || c.isInternalDetail then return ← lean
      let some keep ← explicitArgs f args | lean
      let fn ← mkFn (← showConst c) c
      let ts ← keep.mapM toTerm
      let fn := match fn.vocab with
        | some _ => if fn.paramNames.size == ts.size then fn else { fn with vocab := none }
        | none => fn
      return .pred fn ts
    | .fvar id =>
      let some keep ← explicitArgs f args | lean
      return .pred { shown := (← id.getUserName).toString, const := .anonymous } (← keep.mapM toTerm)
    | _ => lean
end

/-- The constants a statement mentions, through the specs it unfolds. -/
partial def usedConsts (env : Environment) (e : Expr) (seen : NameSet := {}) : NameSet × Array Name := Id.run do
  let mut seen := seen
  let mut out := #[]
  for c in e.getUsedConstants do
    out := out.push c
    if Leanto.Specs.isSpecName c && !seen.contains c then
      seen := seen.insert c
      if let some (.defnInfo d) := env.find? c then
        let (s, o) := usedConsts env d.value seen
        seen := s
        out := out ++ o
  return (seen, out)

/-- Display names: a constant's last component, in full when two different
constants of the statement share it. -/
def displayNames (consts : Array Name) : Std.HashMap Name String := Id.run do
  let consts := consts.toList.eraseDups.toArray
  let short (c : Name) : String :=
    match privateToUserName? c with
    | some u => (u.components.getLast?.map toString).getD (toString u)
    | none => (c.components.getLast?.map toString).getD (toString c)
  let mut out : Std.HashMap Name String := {}
  for c in consts do
    let clash := consts.any fun d => d != c && short d == short c
    out := out.insert c (if clash then userName c else short c)
  return out

/-- The IR of spec `spec`'s statement, with notes for the reader. -/
def review (spec : Name) (vocab : Name → Option VocabEntry := fun _ => none) :
    MetaM (Option (Form × Array String)) := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? spec | return none
  let (_, cs) := usedConsts env d.value
  let notes ← IO.mkRef #[]
  let ctx : Ctx := { vocab, shown := displayNames cs, notes }
  let ns := spec.getPrefix
  let f ← withTheReader Core.Context (fun c => { c with currNamespace := ns, openDecls := [] }) do
    (toForm d.value).run ctx
  return some (f, ← notes.get)

end Leanto.Review.Extract
