import Leanto.Lower.Prims

/-!
# Lowering: state, trust checks, naming, `BEq` validation, invariants and type lowering

Part of `Leanto.Lower` (`Leanto/Lower.lean`).
Uses only public `Lean.Meta` APIs — zero imports of compiler-internal IR.
-/

namespace Leanto.Lower

open Lean Meta
open Leanto.IR (Ty Lit Stmt Arm Field Ctor TypeDecl FnDecl SourceLoc Refine Invariant)

/-! ## Errors -/

structure LowerError where
  decl : Name
  msg : String
  loc : Option SourceLoc
  via : List Name := []

def LowerError.body (e : LowerError) : String :=
  let via := if e.via.isEmpty then "" else
    s!", needed by {" ← ".intercalate (e.via.map (s!"`{·}`"))}"
  s!"{e.msg}\n  in `{e.decl}`{via}"

def LowerError.render (e : LowerError) : String :=
  let where_ := match e.loc with
    | some l => s!"{l.file}:{l.line}:{l.col}: "
    | none => ""
  s!"{where_}error: {e.body}"

/-- For a nullable-shape instance `f._boxed.<types>` (or a specialisation
`f._at_.g.spec_N`), the source declaration it was made for. -/
def specTarget? (n : Name) : Option Name := do
  let cs := n.components
  if let some i := cs.findIdx? (· == `_boxed) then
    guard (i > 0)
    return (cs.take i).foldl (· ++ ·) .anonymous
  let i ← cs.findIdx? (· == `_at_)
  let rest := (cs.drop (i + 1)).dropLast
  guard !rest.isEmpty
  return rest.foldl (· ++ ·) .anonymous

partial def sourceLoc? (n : Name) : CoreM (Option SourceLoc) := do
  let env ← getEnv
  if let some g := specTarget? n then return ← sourceLoc? g
  let some ranges ← findDeclarationRanges? n | return none
  let some idx := env.getModuleIdxFor? n | return none
  let mod := env.header.moduleNames[idx.toNat]!
  let file := mod.components.foldl (fun acc c => if acc.isEmpty then c.toString else acc ++ "/" ++ c.toString) ""
  return some { file := file ++ ".lean", line := ranges.range.pos.line, col := ranges.range.pos.column + 1 }

/-! ## State -/

structure TypeInfo where
  decl : TypeDecl
  numParams : Nat
  /-- Per constructor (full name): its fields, `none` for an erased proof field. -/
  ctors : List (Name × List (Option String))
  isStruct : Bool
  isEnum : Bool
  /-- What decoders check beyond the fields' types (`ctorChecks`). -/
  invariants : List Invariant := []
  deriving Inhabited

/-- Cached trust-check findings for a user declaration (`sorryAx`, `@[implemented_by]`,
unproved `@[csimp]`, `partial`/`opaque`, `unsafe`, custom user `axiom`). -/
structure Taint where
  sorry? : Option (List Name) := none
  impl? : Option (List Name) := none
  csimp? : Option (List Name) := none
  opaque? : Option Name := none
  unsafe? : Option Name := none
  axiom? : Option Name := none
  deriving Inhabited

structure State where
  /-- (TypeScript) `List.toArray`, `Array.toList` and `Array.mk` are written as the IR's
  conversion (`array_to_list`), not as their argument: an IR value's kind (`Val.list`,
  `Val.array`) is then its type's, which TypeScript's values follow (a list is a chain of
  cons cells, an array a JavaScript array). The other languages' lists and arrays need no
  conversion, and their IR is as before. -/
  seqKinds : Bool := false
  /-- Trial (docs/spikes/minimal-core), the environment variable
  `LEANTO_MINIMAL_CORE`: 0 (unset, the default) lowers `List.filter`,
  `List.find?` and `List.any` to their primitives; 1 (`1` or `spec`) compiles
  them from Lean's own definitions, one copy per call site's function argument
  (`specs`), so no function value remains; 2 (`generic`) compiles them from
  Lean's definitions as one library function that takes the function. -/
  minimalCore : Nat := 0
  /-- (`minimalCore` 1) Each copy: the library function it is a copy of, and
  its definition as a closed Lean term (the captured locals first, then the
  library function's other parameters). -/
  specs : NameMap (Name × Expr) := {}
  /-- (`minimalCore` 1) The copy for a (module, closed static arguments). -/
  specNames : Std.HashMap (Name × Expr) Name := {}
  /-- (`minimalCore` 1) The user function a copy was first made for. -/
  specRoot : NameMap Name := {}
  types : Std.HashMap Name TypeInfo := {}
  typeOrder : Array Name := #[]
  fnQueue : Array Name := #[]
  fnSeen : NameSet := {}
  usedBy : NameMap Name := {}
  fns : Array FnDecl := #[]
  errors : Array LowerError := #[]
  skip : Name → Bool := fun _ => false
  /-- Each function's plain body (`dump-ir --plain`, `plainPass`): before
  the self tail call loop, `for` loops written as self-calling helpers. -/
  plain : Std.HashMap Name (List Stmt × Std.HashMap String Ty) := {}
  /-- Instances of generic functions at nullable type arguments (`_boxed`). -/
  insts : NameMap (Name × Array (Option Expr)) := {}
  instNames : Std.HashMap (Name × Array (Option Expr)) Name := {}
  instVars : NameMap (Array Name) := {}
  tyInstNames : Std.HashMap String Name := {}
  /-- Cached trust-check results by declaration. -/
  taint : Std.HashMap Name Taint := {}
  /-- Trusted constants already verified by `checkTrust`. -/
  trusted : NameSet := {}
  /-- Cached user `@[csimp]` replacements whose proofs use `sorryAx` or non-standard axioms. -/
  badCSimp : Option (NameMap Name) := none

abbrev M := StateRefT State MetaM

def isUserModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx =>
    let root := env.header.moduleNames[idx.toNat]!.getRoot
    !(root == `Init || root == `Std || root == `Lean || root == `Lake)

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- What leanto says of a `partial def` (or `opaque`), with rewrites Lean accepts. -/
def partialMsg : String :=
  "`partial` (and `opaque`) definitions are not supported: Lean proves nothing about them, so no spec can hold of them. " ++
  "Recurse on a smaller argument (`xs` of `x :: xs`, `n` of `n + 1`: structural recursion); " ++
  "or keep the recursion and say what decreases, `termination_by <measure>` after the body " ++
  "(and `decreasing_by omega` or `decreasing_by simp_wf; omega` if Lean cannot see it decrease); " ++
  "or add a fuel parameter (`fuel : Nat`, one less on each call, a default result at `0`) " ++
  "and pass a bound from the caller"

/-- User `@[csimp]` lemmas whose proof uses `sorryAx` or a non-standard axiom:
the function each replaces ↦ the lemma. -/
def badCSimps : M (NameMap Name) := do
  if let some m := (← get).badCSimp then return m
  let env ← getEnv
  let mut m : NameMap Name := {}
  for (f, e) in (Lean.Compiler.CSimp.ext.getState env).map.toList do
    if isUserModule env e.thmName then
      let axs ← Lean.collectAxioms e.thmName
      if axs.any (!standardAxioms.contains ·) then
        m := m.insert f e.thmName
  modify fun s => { s with badCSimp := some m }
  return m

/-- A replacement Lean generates itself (`T.ctorIdx` is implemented by
`T.ctorIdx._impl` for every inductive `T`): Lean's code, trusted like the
library's. A user's own `@[implemented_by g]` (even if `g` starts with `_`)
is never exempt. -/
def leanGenerated (env : Environment) (c g : Name) : Bool :=
  match c with
  | .str ind "ctorIdx" =>
    g == c.str "_impl" && match env.find? ind with | some (.inductInfo _) => true | _ => false
  | _ => false

/-- Transitive trust-taint of declaration `c`, walking user declarations it uses. -/
partial def taintOf (visiting : NameSet) (c : Name) : M Taint := do
  if let some t := (← get).taint[c]? then return t
  if visiting.contains c then return {}
  let env ← getEnv
  let bad ← badCSimps
  let mut t : Taint := {}
  if c == ``sorryAx then t := { sorry? := some [] }
  if let some lem := bad.find? c then t := { t with csimp? := some [lem] }
  if isUserModule env c then
    if let some g := Lean.Compiler.implementedByAttr.getParam? env c then
      if !leanGenerated env c g then t := { t with impl? := some [] }
    match env.find? c with
    | some (.axiomInfo _) =>
      if !standardAxioms.contains c then t := { t with axiom? := some c }
    | some (.opaqueInfo _) =>
      t := { t with opaque? := some c }
    | some ci =>
      let code := !(ci matches .thmInfo _)
      if code && ci.isUnsafe then t := { t with unsafe? := some c }
      let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      let visiting := visiting.insert c
      for d in deps do
        if d == c then continue
        let td ← taintOf visiting d
        if t.sorry?.isNone then t := { t with sorry? := td.sorry?.map (d :: ·) }
        if code then
          if t.impl?.isNone then t := { t with impl? := td.impl?.map (d :: ·) }
          if t.csimp?.isNone then t := { t with csimp? := td.csimp?.map (d :: ·) }
          if t.opaque?.isNone then t := { t with opaque? := td.opaque? }
          if t.unsafe?.isNone then t := { t with unsafe? := td.unsafe? }
          if t.axiom?.isNone then t := { t with axiom? := td.axiom? }
    | none => pure ()
  modify fun s => { s with taint := s.taint.insert c t }
  return t

/-- Tightened trust check on kernel constants:
rejects `sorryAx`, custom user `axiom`s, `partial`/`opaque` user defs,
`unsafe` user defs, user `@[implemented_by]` (only exempting Lean's
`*.ctorIdx._impl`), and user `@[csimp]` lemmas whose proofs depend on
`sorryAx` or non-standard axioms. -/
def checkTrust (n : Name) : M Unit := do
  let env ← getEnv
  let src := (specTarget? n).getD n
  let some ci := env.find? src | return
  let chain (p : List Name) : String :=
    if p.isEmpty then "" else s!" (through {", ".intercalate (p.map (s!"`{·}`"))})"
  if isUserModule env src then
    let t ← taintOf {} src
    if let some p := t.sorry? then
      throwError "`{src}` depends on `sorryAx`{chain p.dropLast}: a `sorry`, even in a proof, is not supported in exported code and its dependencies (the generated code would compute values that the types rule out). Prove it, or keep it out of exported code"
    if let some p := t.impl? then
      let f := p.getLast?.getD src
      let g := (Lean.Compiler.implementedByAttr.getParam? env f).getD .anonymous
      throwError "`{f}` has `@[implemented_by {g}]`{chain p.dropLast}, which leanto does not support: Lean runs `{g}`, proofs are about `{f}`, and nothing checks that the two agree (Lean's stored code may even have `{g}` inlined). Remove the attribute, or keep `{f}` out of exported code"
    if let some p := t.csimp? then
      let lem := p.getLast?.getD .anonymous
      let rest := p.dropLast
      throwError "`{rest.getLast?.getD src}` is replaced in compiled code by the `@[csimp]` lemma `{lem}`, whose proof uses `sorryAx` or a non-standard axiom{chain rest.dropLast}: the replacement is not known to agree with the definition. Prove the lemma with the standard axioms, or remove `@[csimp]`"
    if let some _ := t.opaque? then
      throwError partialMsg
    if let some u := t.unsafe? then
      throwError "`unsafe` definitions (`{u}`) are not supported: Lean does not check them, and proofs cannot see into them. Write it as an ordinary (safe) definition"
    if let some a := t.axiom? then
      throwError "custom axiom `{a}` is not allowed in exported code or its dependencies"
  else
    let bad ← badCSimps
    for d in ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
      if let some lem := bad.find? d then
        throwError "`{d}` is replaced in compiled code by the `@[csimp]` lemma `{lem}`, whose proof uses `sorryAx` or a non-standard axiom: the replacement is not known to agree with the definition. Prove the lemma with the standard axioms, or remove `@[csimp]`"

/-! ## Naming helpers -/

def greek : List (Char × Char) :=
  [('α', 'a'), ('β', 'b'), ('γ', 'c'), ('δ', 'd'), ('ε', 'e'), ('σ', 's'), ('τ', 't'),
   ('ι', 'i'), ('κ', 'k'), ('μ', 'm'), ('ν', 'n'), ('ρ', 'r'), ('ω', 'w')]

def localBase (n : Name) : String :=
  let n := n.eraseMacroScopes
  let n := match n with | .num p _ => p | n => n
  let s := match n with | .str _ s => s | _ => "x"
  let cs := s.toList.dropWhile (· == '_')
  let cs := cs.map fun c => match greek.lookup c with
    | some l => l
    | none =>
      if c.isAlphanum then c
      else if '₀'.toNat ≤ c.toNat && c.toNat ≤ '₉'.toNat then Char.ofNat ('0'.toNat + (c.toNat - '₀'.toNat))
      else '_'
  let cs := match cs with
    | [] => ['x']
    | c :: _ => if c.isDigit || c == '_' then 'x' :: cs else cs
  String.ofList cs

def isTempBinder (n : Name) : Bool :=
  let n := n.eraseMacroScopes
  let n := match n with | .num p _ => p | n => n
  match n with
  | .str _ s => s.startsWith "_"
  | _ => true

def sanitizeField (n : Name) : String :=
  let s := match n with | .str _ s => s | _ => "f"
  let cs := s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_'
  String.ofList cs

def queueFn (n : Name) (caller : Option Name := none) : M Unit := do
  if !(← get).fnSeen.contains n then
    modify fun s =>
      let usedBy := match caller with
        | some c => if s.usedBy.contains n then s.usedBy else s.usedBy.insert n c
        | none => s.usedBy
      { s with fnSeen := s.fnSeen.insert n, fnQueue := s.fnQueue.push n, usedBy }

/-! ## Function-local state & lowering destinations -/

structure FnCtx where
  self : Name
  selfParams : List String
  inLambda : Bool := false
  noLoop : Bool := false
  inDo : Bool := false

structure FnState where
  names : Std.HashMap FVarId String := {}
  tys : Std.HashMap FVarId Ty := {}
  tyVars : Std.HashMap FVarId String := {}
  ctorIdxVars : Std.HashMap FVarId (Name × Expr) := {}
  /-- Locals bound to a lambda (`let p := fun x => …`, or a matcher's pattern
  variable bound to one): `lowerSpecCall` (the minimal-core trial) reads
  through them, so a copy's own recursive call has its fixed arguments. -/
  lamVars : Std.HashMap FVarId Expr := {}
  /-- (minimal-core trial) In a copy made by `lowerSpecCall`, its fixed
  function argument: a local that stands for the lambda, written in place
  wherever it is applied (`normHead`), so no closure is made. -/
  inlineLams : Std.HashMap FVarId Expr := {}
  used : Std.HashSet String := {}
  temps : Std.HashSet String := {}

abbrev FnM := ReaderT FnCtx (StateRefT FnState M)

def fresh (binder : Name) (isTemp := false) : FnM String := do
  let base := localBase binder
  let used := (← get).used
  let mut nm := base; let mut k := 2
  while used.contains nm || Leanto.IR.reserved.contains nm do
    nm := s!"{base}{k}"; k := k + 1
  modify fun s => { s with used := s.used.insert nm, temps := if isTemp then s.temps.insert nm else s.temps }
  return nm

def bindVar (id : FVarId) (binder : Name) (t : Ty) (isTemp := false) : FnM String := do
  let nm ← fresh binder isTemp
  modify fun s => { s with names := s.names.insert id nm, tys := s.tys.insert id t }
  return nm

inductive Dest where
  | ret
  | bind (name : String) (ty : Ty) (k : List Stmt)
  | assign (name : String) (k : List Stmt)
  | bindExcept (name : String) (okTy errTy : Ty) (k : List Stmt) (errExit : Leanto.IR.Expr → List Stmt)
  | bindOption (name : String) (valTy : Ty) (k : List Stmt) (noneExit : List Stmt)

def deliver (d : Dest) (e : Leanto.IR.Expr) : List Stmt :=
  match d with
  | .ret => [.return_ e]
  | .bind n t k => .let_ n t e :: k
  | .assign n k => .assign [(n, e)] :: k
  | .bindExcept n okTy errTy k errExit =>
    match e with
    | .prim .except_ok [v] => .let_ n okTy v :: k
    | .prim .except_error [ev] => errExit ev
    | _ =>
      let tmp := s!"_ex_{n}"
      let ev := s!"_err_{n}"
      [.let_ tmp (.except errTy okTy) e,
       .match_ (.var tmp) (.except errTy okTy) [
         .mk "error" [("error", ev)] (errExit (.var ev)),
         .mk "ok" [("ok", n)] k
       ] none]
  | .bindOption n valTy k noneExit =>
    match e with
    | .prim .option_some [v] | .prim .option_some_boxed [v] => .let_ n valTy v :: k
    | .prim .option_none [] => noneExit
    | _ =>
      let tmp := s!"_opt_{n}"
      [.let_ tmp (.option valTy) e,
       .match_ (.var tmp) (.option valTy) [
         .mk "none" [] noneExit,
         .mk "some" [("val", n)] k
       ] none]

inductive DoMonad where
  | id
  | except (errTy : Ty)
  | option
  deriving BEq

/-! ## Ordered maps (`Std.TreeMap`, `Std.TreeSet`): the key types and comparators -/

/-- The builtin `Ord` instances an ordered map's comparator may be
(docs/design.md §3.3.1), each for the key type it orders. -/
def orderedInstances : List (Name × Name) := [
  (``instOrdNat, ``Nat), (``instOrdInt, ``Int), (``String.instOrd, ``String),
  (``instOrdChar, ``Char), (``instOrdBool, ``Bool), (``UInt8.instOrd, ``UInt8),
  (``UInt16.instOrd, ``UInt16), (``UInt32.instOrd, ``UInt32), (``UInt64.instOrd, ``UInt64)]

/-- The error for an ordered map of keys `k` with comparator `cmp` that leanto
does not translate (docs/design.md §3.3.1), or none when it does. The
comparator must be the default one, `@compare K inst` with `inst` a builtin
`Ord` instance of `K` (`TreeMap String Nat` elaborates to that), so a user's
own `Ord` instance, a `deriving Ord`, `lexOrd` or a `fun a b => …` is refused. -/
def orderedKeyError? (k cmp : Expr) : MetaM (Option MessageData) := do
  let k ← whnfR k
  let kName := k.constName?
  let kOk := kName.any fun n => (orderedInstances.map (·.2)).contains n
  let ok : Bool := match cmp.getAppFn.constName?, cmp.getAppArgs.toList with
    | some ``compare, [kc, inst] =>
      kOk && kc.constName? == kName &&
        match inst.constName? with
        | some i => orderedInstances.any fun (inst', k') => inst' == i && some k' == kName
        | none => false
    | _, _ => false
  if kOk && ok then return none
  if !kOk then
    return some m!"`Std.TreeMap`/`Std.TreeSet` with keys of type `{k}` are not supported yet: an ordered map orders its keys by the builtin `compare` of their type, so keys must be `Nat`, `Int`, `String`, `Char`, `Bool` or `UIntN` (pairs, options, lists and structures are a later step; docs/limitations.md)"
  return some m!"`Std.TreeMap`/`Std.TreeSet` with the comparator `{← ppExpr cmp}` are not supported: the generated map orders its keys by the builtin `compare` of their type. A user's `Ord` instance, `deriving Ord`, `lexOrd` or a `fun a b => …` comparator is not translated; use the default comparator (`Std.TreeMap {k} V`)"

/-- Whether `n` comes from Lean's library (`Init`, `Std`, `Lean`, `Lake`) or
leanto's own (`Leanto`: `Nat53`'s instances). -/
def isLibraryConst (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some idx =>
    let root := env.header.moduleNames[idx.toNat]!.getRoot
    root == `Init || root == `Std || root == `Lean || root == `Lake || root == `Leanto

/-- Whether `inst` is the instance Lean itself infers for its class at its
type (`BEq Nat`, `Max Nat`, `Add Nat`, …), so a primitive that implements
that default (structural equality, the builtin order, `+`) may ignore it.

An allow-list, not a block-list: the instance must be definitionally equal,
at reducible-and-instances transparency, to what `synthInstance` gives, and
neither may mention a constant outside the library. Anything else (a free
variable, a user instance, `⟨fun a b => …⟩`, or one assembled from library
pieces such as `beqOfOrd (Ord.on inferInstance String.toLower)` or
`maxOfLe` over a reversed `≤`) is not the default, and the caller lowers
the generic definition, which uses the instance it is given. A false
`false` costs only speed; a false `true` would be wrong output. -/
def isDefaultInst? (inst : Expr) : MetaM Bool := do
  let inst ← instantiateMVars inst
  if inst.hasFVar || inst.hasMVar || inst.hasLooseBVars then return false
  let env ← getEnv
  let library (e : Expr) : Bool := e.getUsedConstants.all (isLibraryConst env)
  unless library inst do return false
  try
    let cls ← Meta.inferType inst
    let some std ← Meta.synthInstance? cls | return false
    let std ← instantiateMVars std
    unless library std do return false
    Meta.withReducibleAndInstances (Meta.isDefEq inst std)
  catch _ => return false

/-! ## `BEq` validation for native `Std.HashMap` / `Std.HashSet` keys -/

/-- Whether `e` is a projection out of (or mentions) one of Lean's `Std.*Package`
order packages (`Std.PreorderPackage`, `Std.LinearOrderPackage`, …). -/
partial def ofOrderPackage (e : Expr) : Bool :=
  match e.consumeMData with
  | .proj tn _ st => (tn.getPrefix == `Std && tn.getString!.endsWith "Package") || ofOrderPackage st
  | .const c _ =>
    (c.getPrefix == `Std && c.getString!.endsWith "Package") ||
    c.getString!.endsWith "OrderPackage" ||
    (c.getPrefix.getPrefix == `Std && c.getPrefix.getString!.endsWith "Package")
  | .app f a => ofOrderPackage f || ofOrderPackage a
  | _ => false

/-- Is `inst : BEq k` (`k` a key accepted by `isValueKey`) equality by value,
which is how every generated map compares keys? If not, returns the offending
instance expression. -/
partial def nonValueBEq? (k inst : Expr) (fuel : Nat := 8) : MetaM (Option Expr) := do
  let inst ← instantiateMVars inst
  let env ← getEnv
  let fuel' ← match fuel with | 0 => return some inst | f + 1 => pure f
  let some c := inst.getAppFn.constName? |
    if (inst.hasFVar || ofOrderPackage inst) && !k.hasFVar then
      nonValueBEq? k (← Meta.synthInstance (← Meta.mkAppM ``BEq #[k])) fuel'
    else return some inst
  if c == ``instBEqOfDecidableEq then return none
  if c == ``Leanto.Nat53.instBEq || c == ``Leanto.Int53.instBEq then return none
  let some kn := k.getAppFn.constName? | return some inst
  if mapKeyTypes.contains kn then
    -- a builtin key type: generated maps compare its keys structurally, so
    -- the instance must be the default one (`isDefaultInst?`), not merely
    -- built from library constants (`beqOfOrd (Ord.on … String.toLower)`)
    return if ← isDefaultInst? inst then none else some inst
  if kn == ``Prod then
    let #[a, b] := k.getAppArgs | return some inst
    let #[_, _, ia, ib] := inst.getAppArgs | return some inst
    unless c == ``instBEqProd do return some inst
    if let some bad ← nonValueBEq? a ia fuel' then return some bad
    return ← nonValueBEq? b ib fuel'
  match env.find? kn with
  | some (.defnInfo dv) =>
    let unfolded := (mkAppN (dv.value.instantiateLevelParams dv.levelParams k.getAppFn.constLevels!) k.getAppArgs).headBeta
    nonValueBEq? unfolded inst fuel'
  | some (.inductInfo iv) =>
    let beq (x y : Expr) : MetaM Expr := Meta.mkAppOptM ``BEq.beq #[k, inst, x, y]
    let us := k.getAppFn.constLevels!
    try
      if iv.ctors.length == 1 then
        let ctor := iv.ctors.head!
        let cv ← getConstInfoCtor ctor
        let cty := cv.type.instantiateLevelParams cv.levelParams us
        Meta.forallTelescope cty fun as _ => Meta.forallTelescope cty fun bs _ => do
          let mut eqs := #[]
          for a in as, b in bs do
            let t ← Meta.inferType a
            let i ← Meta.synthInstance (← Meta.mkAppM ``BEq #[t])
            if let some bad ← nonValueBEq? t i fuel' then return some bad
            eqs := eqs.push (← Meta.mkAppOptM ``BEq.beq #[t, i, a, b])
          let rhs := match eqs.back? with
            | none => mkConst ``Bool.true
            | some last => eqs.pop.foldr (fun e acc => mkApp2 (mkConst ``and) e acc) last
          let ok ← Meta.isDefEq (← beq (mkAppN (mkConst ctor us) as) (mkAppN (mkConst ctor us) bs)) rhs
          return if ok then none else some inst
      else
        let cs := iv.ctors.toArray.map (mkConst · us)
        for ci in cs, i in [0:cs.size] do
          for cj in cs, j in [0:cs.size] do
            unless ← Meta.isDefEq (← beq ci cj) (toExpr (i == j)) do return some inst
        return none
    catch _ => return some inst
  | _ => return some inst

/-- The error for a map or set keyed by `k` whose `BEq` instance `inst` is not
equality by value, if it is not. -/
def keyBEqError? (what : String) (k : Expr) (inst? : Option Expr := none) : MetaM (Option MessageData) := do
  let inst ← match inst? with
    | some i => pure i
    | none =>
      try Meta.synthInstance (← Meta.mkAppM ``BEq #[k])
      catch _ => return none
  let some bad ← nonValueBEq? k inst | return none
  let bad := if bad.getAppFn.isConst && !bad.isAppOf ``BEq.mk then m!"`{bad}`"
    else m!"(a hand-written `BEq.mk …`)"
  if let some kn := k.getAppFn.constName? then
    if mapKeyTypes.contains kn then
      return some m!"{what} with keys of type `{k}` is not supported: its `BEq` instance {bad} is not the default one (generated maps and sets compare `{k}` keys with the builtin equality). Use the default instance, and key the map by the normalized value instead (for example a lower-cased string, or `n % 10`)"
  return some m!"{what} with keys of type `{k}` is not supported: its `BEq` instance {bad} is not equality by value (generated maps and sets compare keys field by field, like `deriving BEq` or `deriving DecidableEq`). Derive the instance, or key the map by a value that keeps only the fields that matter"

/-- Whether `e` is an error produced by `keyBEqError?`. -/
def isKeyBEqError (e : Exception) : CoreM Bool := do
  return ((← e.toMessageData.toString).splitOn "is not equality by value").length > 1

/-! ## Type helpers -/

/-- Positions of instance-implicit parameters of an inductive type
(`structure Map (K V) [BEq K]`: position 2). -/
def instParams (iv : InductiveVal) : List Nat := Id.run do
  let mut e := iv.type
  let mut out := []
  for i in [0:iv.numParams] do
    match e with
    | .forallE _ _ b bi =>
      if bi.isInstImplicit then out := out ++ [i]
      e := b
    | _ => break
  return out

/-- For `BEq T` with `T` a builtin type, the element type and the primitive that
is its `==`. -/
def nativeBEq? (t : Expr) : MetaM (Option (Expr × IR.Prim)) := do
  let t ← whnfR t
  match t with
  | .app (.const ``BEq _) elemTy =>
    let elemTy' ← whnfR elemTy
    match elemTy'.getAppFn.constName? with
    | some ``String => return some (elemTy', .string_eq)
    | some ``Nat => return some (elemTy', .nat_eq)
    | some ``Int => return some (elemTy', .int_eq)
    | some ``Char => return some (elemTy', .char_eq)
    | some ``Bool => return some (elemTy', .bool_eq)
    | some ``UInt8 => return some (elemTy', (.uint 8 "eq"))
    | some ``UInt16 => return some (elemTy', (.uint 16 "eq"))
    | some ``UInt32 => return some (elemTy', (.uint 32 "eq"))
    | some ``UInt64 | some ``USize => return some (elemTy', (.uint 64 "eq"))
    | some ``Int8 => return some (elemTy', (.sint 8 "eq"))
    | some ``Int16 => return some (elemTy', (.sint 16 "eq"))
    | some ``Int32 => return some (elemTy', (.sint 32 "eq"))
    | some ``Int64 | some ``ISize => return some (elemTy', (.sint 64 "eq"))
    | some ``Leanto.Nat53 => return some (elemTy', .n53_eq)
    | some ``Leanto.Int53 => return some (elemTy', .i53_eq)
    | _ => return none
  | _ => return none

/-- The free variables of `e`, in order of first occurrence, after `acc`. -/
partial def fvarsInOrder (e : Expr) (acc : Array FVarId) : Array FVarId :=
  match e with
  | .fvar id => if acc.contains id then acc else acc.push id
  | .app f a => fvarsInOrder a (fvarsInOrder f acc)
  | .forallE _ d b _ | .lam _ d b _ => fvarsInOrder b (fvarsInOrder d acc)
  | .letE _ t v b _ => fvarsInOrder b (fvarsInOrder v (fvarsInOrder t acc))
  | .mdata _ e | .proj _ _ e => fvarsInOrder e acc
  | _ => acc

/-- A short name for a type (`Option (Option Nat)` → `OptionOptionNat`). -/
partial def tyTagOf : Ty → String
  | .nat | .index => "Nat" | .int => "Int" | .bool => "Bool" | .string => "String"
  | .float => "Float"
  | .unit => "Unit" | .char => "Char" | .uint b => s!"UInt{b}" | .sint b => s!"Int{b}"
  | .bounded s => if s then "Int53" else "Nat53"
  | .list t => "List" ++ tyTagOf t | .array t => "Array" ++ tyTagOf t
  | .option t => "Option" ++ tyTagOf t
  | .except a b => "Except" ++ tyTagOf a ++ tyTagOf b
  | .prod a b => "Prod" ++ tyTagOf a ++ tyTagOf b
  | .map a b => "Map" ++ tyTagOf a ++ tyTagOf b
  | .tmap a b => "TMap" ++ tyTagOf a ++ tyTagOf b
  | .fn _ _ => "Fn"
  | .named n as => (match n with | .str _ s => String.ofList (s.toList.filter Char.isAlphanum) | _ => "T") ++ String.join (as.map tyTagOf)
  | .var v => v.capitalize
  | .strBuf => "StrBuf"

/-- `t` with type parameters replaced. -/
partial def tySubstVars (sub : List (String × Ty)) : Ty → Ty
  | .var v => (sub.lookup v).getD (.var v)
  | .named n as => .named n (as.map (tySubstVars sub))
  | .fn as r => .fn (as.map (tySubstVars sub)) (tySubstVars sub r)
  | .list t => .list (tySubstVars sub t)
  | .array t => .array (tySubstVars sub t)
  | .option t => .option (tySubstVars sub t)
  | .except a b => .except (tySubstVars sub a) (tySubstVars sub b)
  | .prod a b => .prod (tySubstVars sub a) (tySubstVars sub b)
  | .map a b => .map (tySubstVars sub a) (tySubstVars sub b)
  | t => t

/-- The shape of nullable type `t`: `Option (Option Nat)` →
`Option (Option #i)`, with `Nat` pushed to `holes`. -/
def tyShape (t : Ty) (holes : Array Ty) : Ty × Array Ty :=
  match t with
  | .option a =>
    if a.nullable then
      let (a', hs) := tyShape a holes
      (.option a', hs)
    else (.option (.var s!"#{holes.size}"), holes.push a)
  | t => (t, holes)

/-! ## Decoder refinements and invariants (`ctorChecks`)

`Fin n` lowers to `.nat`, `Vector α n` to `.array α`, and proof fields are
erased. Decoders building values from untrusted JSON must check these
refinements (`IR.Refine`) and propositions (`IR.Invariant`, decided by
generated `T.<field>_ok` functions added to the environment). -/

/-- A natural number literal `b` stands for, if closed and evaluable. -/
def natValue? (b : Expr) : MetaM (Option Nat) := do
  let b ← instantiateMVars b
  if b.hasFVar || b.hasLooseBVars || b.hasMVar then return none
  if let some n ← (Meta.evalNat b).run then return some n
  let b ← Meta.whnf b
  if let some n := b.rawNatLit? then return some n
  return none

/-- What a decoder must check of a value of kernel type `e` (lowered as `t`)
beyond `t`; an error when it cannot (uncomputable bound, nested subtype, etc.). -/
partial def refineOf (e : Expr) (t : Ty) : MetaM (Except String Refine) := do
  let e ← Meta.whnfR e
  let some n := e.getAppFn.constName? | return .ok .plain
  let as := e.getAppArgs
  let args (pairs : List (Expr × Ty)) : MetaM (Except String Refine) := do
    let mut rs := #[]
    for (a, t) in pairs do
      match ← refineOf a t with
      | .ok r => rs := rs.push r
      | .error m => return .error m
    return .ok (if rs.all (·.isPlain) then .plain else .args rs.toList)
  match n, as, t with
  | ``Fin, #[b], _ =>
    match ← natValue? b with
    | some k => return .ok (.fin k)
    | none => return .error s!"the bound of `{← Meta.ppExpr e}` inside another type is not a number leanto can compute"
  | ``Vector, #[a, b], .array t' =>
    let some k ← natValue? b
      | return .error s!"the size of `{← Meta.ppExpr e}` inside another type is not a number leanto can compute"
    return (← refineOf a t').map (.vector k ·)
  | ``Subtype, #[_, p], _ =>
    return .error s!"the proposition of a subtype inside another type (`{← Meta.ppExpr p}`) is not checked"
  | ``String.Pos, _, _ | ``String.Slice.Pos, _, _ =>
    return .error s!"whether a `{n}` is a valid position is not checked"
  | ``List, #[a], .list t' | ``Array, #[a], .array t' | ``Option, #[a], .option t' => args [(a, t')]
  | ``Prod, #[a, b], .prod ta tb | ``Except, #[a, b], .except ta tb => args [(a, ta), (b, tb)]
  | ``Std.HashMap, #[k, v, _, _], .map tk tv => args [(k, tk), (v, tv)]
  | ``Std.HashSet, #[k, _, _], .map tk _ => args [(k, tk)]
  | ``Std.TreeMap, #[k, v, _], .tmap tk tv => args [(k, tk), (v, tv)]
  | ``Std.TreeSet, #[k, _], .tmap tk _ => args [(k, tk)]
  | _, _, .named m tys =>
    let some (.inductInfo iv) := (← getEnv).find? n | return .ok .plain
    let inst := instParams iv
    let as := as.toList.zipIdx.filterMap fun (a, i) => if inst.contains i then none else some a
    if m == n && as.length == tys.length then return ← args (as.zip tys)
    -- a `_boxed` copy at other arguments: only if nothing is refined
    match ← args (as.map (·, Ty.unit)) with
    | .ok .plain => return .ok .plain
    | .ok _ => return .error s!"`{← Meta.ppExpr e}` at these arguments has a copy whose decoder would not check them"
    | .error m => return .error m
  | _, _, _ => return .ok .plain

/-- A field's refinement, and the proposition about it a decoder must check
on the decoded fields when its bound depends on another field (`Fin n`,
`Vector α n`, `{x // p x}` at the top of the field). -/
def fieldRefine (x : Expr) (t : Ty) : MetaM (Except String Refine × Option Expr) := do
  let e ← Meta.whnfR (← Meta.inferType x)
  let as := e.getAppArgs
  match e.getAppFn.constName?, as, t with
  | some ``Fin, #[b], _ =>
    if (← natValue? b).isNone && b.hasFVar then
      return (.ok .plain, some (← Meta.mkAppM ``LT.lt #[← Meta.mkAppM ``Fin.val #[x], b]))
    return (← refineOf e t, none)
  | some ``Vector, #[a, b], .array t' =>
    if (← natValue? b).isNone && b.hasFVar then
      let r := (← refineOf a t').map fun r => if r.isPlain then .plain else .args [r]
      return (r, some (← Meta.mkEq (← Meta.mkAppM ``Vector.size #[x]) b))
    return (← refineOf e t, none)
  | some ``Subtype, #[a, p], _ =>
    return (← refineOf a t, some (Expr.headBeta (.app p (← Meta.mkAppM ``Subtype.val #[x]))))
  | _, _, _ => return (← refineOf e t, none)

/-- `{base}.{field}_ok` (`_ok2`, … if taken): the function deciding a
constructor's invariant about `field`. -/
def checkName (base : Name) (field : String) : CoreM Name := do
  let mut n := base.str s!"{field}_ok"
  let mut i := 2
  while (← getEnv).contains n do
    n := base.str s!"{field}_ok{i}"
    i := i + 1
  return n

/-- The invariants of constructor `cv` of type `ty` (IR constructor name
`ctor`), and the refinements of its data fields (`fields`: `none` for a proof).
Runs directly on kernel `cv.type` and adds the `Bool`-valued check functions
(`T.<field>_ok`) to the environment. -/
def ctorChecks (ty : Name) (ctor : String) (cv : ConstructorVal) (isStruct : Bool)
    (fields : List (Option (Name × Field))) : MetaM (List (Option (Name × Field)) × List Invariant) := do
  let loc (field : Name) : CoreM (Option SourceLoc) := do
    if let some l ← sourceLoc? (if isStruct then ty ++ field else cv.name) then return some l
    sourceLoc? ty
  let (fs, pending) ← withNewMCtxDepth <| Meta.forallTelescope cv.type fun xs _ => do
    let params := xs.extract 0 cv.numParams
    let xs := xs.extract cv.numParams xs.size
    if xs.size != fields.length then
      throwError "internal: `{cv.name}` has {xs.size} fields, expected {fields.length}"
    let mut out := #[]
    let mut pending : Array (Name × String × Except String (Expr × List String)) := #[]
    for (x, f?) in xs.toList.zip fields do
      let lname := (← x.fvarId!.getDecl).userName
      let prop? ← match f? with
        | none => pure (some (← Meta.inferType x))
        | some (b, f) =>
          let (r, p?) ← fieldRefine x f.ty
          match r with
          | .ok r => out := out.push (some (b, { f with refine := r }))
          | .error m =>
            out := out.push f?
            pending := pending.push (lname, ← (do return toString (← Meta.ppExpr (← Meta.inferType x))), .error m)
          pure p?
      let some p := prop? | continue
      let text := (toString (← Meta.ppExpr p)).replace "\n" " "
      let text := " ".intercalate ((text.splitOn " ").filter (· != ""))
      pending := pending.push (lname, text, ← decideFn params xs fields p)
      if f?.isNone then out := out.push none
    return (out.toList, pending)
  let mut invs := []
  for (field, prop, chk) in pending do
    let check ← match chk with
      | .error m => pure (.error m)
      | .ok (value, args) =>
        let base := if isStruct then ty else cv.name
        let n ← checkName base (localBase field)
        let vty ← withNewMCtxDepth (instantiateMVars (← Meta.inferType value))
        let dv : DefinitionVal := { name := n, levelParams := cv.levelParams, type := vty, value := value, hints := ReducibilityHints.abbrev, safety := DefinitionSafety.safe }
        addDecl (Declaration.defnDecl dv)
        pure (.ok (n, args))
    invs := invs ++ [{ type := ty, ctor := ctor, field := field.toString, prop := prop, check := check, loc := (← loc field) : Invariant }]
  return (fs, invs)
where
  /-- `fun <type params> <fields p reads> => decide p`, and the IR names of
  those fields; or why there is none. -/
  decideFn (params xs : Array Expr) (fields : List (Option (Name × Field))) (p : Expr) :
      MetaM (Except String (Expr × List String)) := do
    let uses (e : Expr) (x : Expr) : Bool := e.containsFVar x.fvarId!
    let used := (xs.toList.zip fields).filter fun (x, _) => uses p x
    if used.any (·.2.isNone) then return .error "it is about another proof field"
    let used := used.filterMap fun (x, f?) => f?.map fun (_, f) => (x, f.name)
    let mut needed := #[]
    for q in params do
      let mut need := uses p q
      for (x, _) in used do
        if uses (← Meta.inferType x) q then need := true
      if need then
        unless (← Meta.inferType q).isSort do return .error "it depends on a parameter of the type that is not a type"
        needed := needed.push q
    let dec ← try Meta.mkDecide p
      catch _ => return .error "it is not decidable (no `Decidable` instance)"
    let value ← instantiateMVars (← Meta.mkLambdaFVars (needed ++ used.toArray.map (·.1)) dec)
    if value.hasFVar || value.hasMVar then
      return .error "deciding it needs an instance parameter of the type"
    return .ok (value, used.map (·.2))

/-! ## Type lowering (directly from kernel `Expr` & `InductiveVal`) -/

/-- Reject a type whose field or constructor names would collide in generated
code (equal after dropping underscores and ignoring case). -/
def checkDistinct (what : String) (names : List (Name × String)) : M Unit := do
  let key (s : String) : String := String.ofList (s.toList.filter (· != '_') |>.map Char.toLower)
  let mut seen : Std.HashMap String (Name × String) := {}
  for (orig, ir) in names do
    if let some (prev, prevIr) := seen[key ir]? then
      if prevIr == ir then
        throwError "{what}: `{prev}` and `{orig}` would both be named `{ir}` in generated code; rename one of them"
      else
        throwError "{what}: `{prev}` and `{orig}` differ only in case or underscores, which generated Ruby, Python, Rust and Go names do not keep apart; rename one of them"
    seen := seen.insert (key ir) (orig, ir)

mutual

/-- Type parameters of an already-lowered user type `n`. -/
partial def typeParams (n : Name) : M (List String) := do
  return match (← get).types[n]? with
    | some { decl := .struct _ ps _, .. } | some { decl := .union _ ps _, .. } => ps
    | _ => []

/-- Whether a field of user type `n` wraps type parameter `p` in `Option`,
directly or through another user type. -/
partial def optionParam (n : Name) (p : String) (seen : List Name := []) : M Bool := do
  let fields : List Field := match (← get).types[n]? with
    | some { decl := .struct _ _ fs, .. } => fs
    | some { decl := .union _ _ cs, .. } => cs.flatMap (·.fields)
    | _ => []
  for f in fields do
    if ← wrapsOption n p (n :: seen) f.ty then return true
  return false

partial def wrapsOption (n : Name) (p : String) (seen : List Name) : Ty → M Bool
  | .option (.var q) => return q == p
  | .option t | .list t | .array t => wrapsOption n p seen t
  | .except a b | .prod a b | .map a b | .tmap a b => do
    return (← wrapsOption n p seen a) || (← wrapsOption n p seen b)
  | .fn as r => do
    for a in r :: as do
      if ← wrapsOption n p seen a then return true
    return false
  | .named m ts => do
    for t in ts do
      if ← wrapsOption n p seen t then return true
    if seen.contains m then return false
    for (q, t) in (← typeParams m).zip ts do
      if t == .var p && (← optionParam m q seen) then return true
    return false
  | _ => return false

/-- A field type after substitution: its user types at nullable arguments
become `_boxed` copies too. -/
partial def normTy : Ty → M Ty
  | .named n as => do namedTy n (← as.mapM normTy)
  | .fn as r => do return .fn (← as.mapM normTy) (← normTy r)
  | .list t => do return .list (← normTy t)
  | .array t => do return .array (← normTy t)
  | .option t => do return .option (← normTy t)
  | .except a b => do return .except (← normTy a) (← normTy b)
  | .prod a b => do return .prod (← normTy a) (← normTy b)
  | .map a b => do return .map (← normTy a) (← normTy b)
  | t => pure t

/-- The copy of user type `n` (parameters `ps`) at `key`, whose shapes have
`nHoles` holes `#0`, `#1`, …. -/
partial def ensureTypeInst (n : Name) (ps : List String) (key : List (Option Ty)) (nHoles : Nat) : M Name := do
  let k := s!"{n}|{reprStr key}"
  if let some m := (← get).tyInstNames[k]? then return m
  let ps' := (ps.zip key).filterMap fun (p, k) => if k.isNone then some p else none
  let mut xs : List String := []
  for _ in List.range nHoles do
    let mut x := "t"
    let mut i := 2
    while ps'.contains x || xs.contains x do
      x := s!"t{i}"
      i := i + 1
    xs := xs ++ [x]
  let vs := (List.range nHoles).map (s!"#{·}")
  let ren := vs.zip (xs.map Ty.var)
  let key := key.map (·.map (tySubstVars ren))
  let tag := String.join (key.filterMap (·.map tyTagOf))
  let mut m := (n.str "_boxed").str tag
  let mut i := 2
  while (← get).types.contains m do
    m := (n.str "_boxed").str s!"{tag}{i}"
    i := i + 1
  let some info := (← get).types[n]? | throwError "internal: no type info for `{n}`"
  -- reserve the name (the type may refer to itself)
  modify fun s => { s with tyInstNames := s.tyInstNames.insert k m, types := s.types.insert m info }
  let sub := (ps.zip key).filterMap fun (p, k) => k.map (p, ·)
  let ps' := ps' ++ xs
  let fix (f : Field) : M Field := do return { f with ty := ← normTy (tySubstVars sub f.ty) }
  let decl ← match info.decl with
    | .struct _ _ fs => pure (TypeDecl.struct m ps' (← fs.mapM fix))
    | .union _ _ cs => pure (TypeDecl.union m ps' (← cs.mapM fun c => do return { c with fields := ← c.fields.mapM fix }))
    | d => pure d
  let refined := match info.decl with
    | .struct _ _ fs => fs.any (!·.refine.isPlain)
    | .union _ _ cs => cs.any (·.fields.any (!·.refine.isPlain))
    | _ => false
  let why := "it is a copy of the type at an `Option` type argument, which leanto's decoders do not check"
  let invariants := info.invariants.map fun i =>
    { i with type := m, check := if i.check matches .ok _ then .error why else i.check }
  let loc ← sourceLoc? n
  let invariants := if refined then
      invariants ++ [{ type := m, ctor := "", field := "_", prop := "its refined fields", check := .error why, loc }]
    else invariants
  modify fun s => { s with types := s.types.insert m { info with decl, invariants }, typeOrder := s.typeOrder.push m }
  return m

/-- User type `n` at `tys`. A field `Option α` of a type instantiated with a
nullable `α` is a boxed `Option`: such an instantiation gets a `_boxed` copy
at that shape (`n._boxed.<types>`). -/
partial def namedTy (n : Name) (tys : List Ty) : M Ty := do
  let ps ← typeParams n
  let mut key : List (Option Ty) := []
  let mut holes : Array Ty := #[]
  for (p, t) in ps.zip tys do
    if t.nullable && (← optionParam n p) then
      let (sh, hs) := tyShape t holes
      holes := hs
      key := key ++ [some sh]
    else key := key ++ [none]
  if key.all (·.isNone) then return .named n tys
  let rest := (tys.zip key).filterMap fun (t, k) => if k.isNone then some t else none
  return .named (← ensureTypeInst n ps key holes.size) (rest ++ holes.toList)

partial def ensureType (n : Name) : M TypeInfo := do
  if let some info := (← get).types[n]? then return info
  let env ← getEnv
  let some (.inductInfo iv) := env.find? n | throwError "not an inductive type: `{n}`"
  if iv.numIndices > 0 then throwError "indexed inductive `{n}` is not supported"
  -- no value of it exists, and an enum with no constructors is no valid
  -- type in any language (`export type T = ;`, `Literal[]`): refuse it
  if iv.ctors.isEmpty then
    throwError "`{n}` has no constructors; no value of it exists, and leanto cannot generate code for an empty type (use `Unit`, or an inductive with a constructor)"
  -- reserve the name (recursive types refer to themselves); undo on error
  modify fun s => { s with types := s.types.insert n default }
  try
    let inst := instParams iv
    let tparams ← forallTelescope iv.type fun xs _ => do
      let mut tps : List String := []
      let mut used : Std.HashSet String := {}
      for i in [0:iv.numParams] do
        if inst.contains i then continue
        let x := xs[i]!
        let ld ← x.fvarId!.getDecl
        let base := localBase ld.userName
        let mut nm := base; let mut k := 2
        while used.contains nm do nm := s!"{base}{k}"; k := k + 1
        used := used.insert nm
        tps := tps ++ [nm]
      return tps
    let isStruct := isStructure env n
    let mut ctorsInfo : List (Name × List (Option String)) := []
    let mut irCtors : List Ctor := []
    let mut invariants : List Invariant := []
    for cname in iv.ctors do
      let some (.ctorInfo cv) := env.find? cname | throwError "missing ctor `{cname}`"
      let ctorFields ← forallTelescope cv.type fun xs _ => do
        let mut fvs : Std.HashMap FVarId String := {}
        let mut tpIdx := 0
        for i in [0:iv.numParams] do
          if inst.contains i then continue
          if let some nm := tparams[tpIdx]? then
            fvs := fvs.insert xs[i]!.fvarId! nm
          tpIdx := tpIdx + 1
        let mut fs : List (Option (Name × Field)) := []
        for i in [iv.numParams:xs.size] do
          let x := xs[i]!
          let ld ← x.fvarId!.getDecl
          if ← isProp ld.type then
            fs := fs ++ [none]
          else
            let rawName := ld.userName
            let fname := localBase rawName
            let key := Leanto.EncodeJson.Deriving.key rawName
            let ft ← lowerTy fvs ld.type
            fs := fs ++ [some (rawName, { name := fname, ty := ft, key })]
        return fs
      checkDistinct s!"fields of `{if iv.ctors.length == 1 then n else cname}`"
        (ctorFields.filterMap id |>.map fun (o, f) => (o, f.name))
      let cnameId := sanitizeField cname
      let (ctorFields, invs) ← ctorChecks n (if isStruct then "" else cnameId) cv isStruct ctorFields
      invariants := invariants ++ invs
      irCtors := irCtors ++ [{ name := cnameId, fields := ctorFields.filterMap (·.map (·.2)), tag := cname.getString! }]
      ctorsInfo := ctorsInfo ++ [(cname, ctorFields.map (·.map (·.2.name)))]
    checkDistinct s!"constructors of `{n}`"
      (iv.ctors.map fun c => (Name.mkSimple c.getString!, sanitizeField c))
    let isEnum := !isStruct && tparams.isEmpty && irCtors.all (·.fields.isEmpty)
    if isEnum then
      invariants := invariants.map fun i => { i with check := .error "a constructor of an enum-like type (no data fields) has nothing it could be checked against" }
    let decl : TypeDecl :=
      if isStruct then .struct n tparams (irCtors.head!.fields)
      else if isEnum then .enum n (irCtors.map (·.name)) (irCtors.map (·.jsonTag))
      else .union n tparams irCtors
    let info : TypeInfo := { decl, numParams := iv.numParams, ctors := ctorsInfo, isStruct, isEnum, invariants }
    modify fun s => { s with types := s.types.insert n info, typeOrder := s.typeOrder.push n }
    return info
  catch e =>
    modify fun s => { s with types := s.types.erase n }
    throw e

partial def lowerTy (fvars : Std.HashMap FVarId String) (e : Expr) : M Ty := do
  -- Reject effectful and internal types before `whnfR` unfolds abbreviations (e.g. `IO` → `EIO`)
  if let some n := e.getAppFn.constName? then
    if effectTypes.contains n then
      throwError "`{n}` is not allowed in exported code: effects (`IO`, `ST`, …) stay in the host app (docs/design.md §3.6–3.7)"
    if internalTypes.contains n then
      throwError "`{n}` (a Lean runtime type) is not supported"
  let e ← whnfR e
  match e with
  | .fvar id =>
    match fvars[id]? with
    | some n => return .var n
    | none => throwError "type depends on a value (dependent types are not supported)"
  | .forallE .. =>
    forallTelescope e fun xs body => do
      let mut ps := []
      for x in xs do
        let ld ← x.fvarId!.getDecl
        if (← isProp ld.type) || (← whnfR ld.type).isSort then continue
        ps := ps ++ [← lowerTy fvars ld.type]
      let r ← lowerTy fvars body
      if ps.isEmpty then return r else return .fn ps r
  | _ =>
    let fn := e.getAppFn
    let as := e.getAppArgs
    if fn.isSort then throwError "types as values (`{← ppExpr e}`) are not supported"
    let some n := fn.constName? | throwError "unsupported type `{← ppExpr e}`"
    match n, as with
    | ``Nat, #[] => return .nat
    | ``Int, #[] => return .int
    | ``Bool, #[] | ``Decidable, #[_] => return .bool
    | ``String, #[] | ``String.Slice, #[] => return .string
    | ``String.Pos.Raw, #[] | ``String.Pos, #[_] | ``String.Slice.Pos, #[_] => return .nat
    | ``Std.Iter, #[α, β] =>
      let α ← whnfR α
      if isSplitIter α then return .list (← lowerTy fvars β)
      throwError iterError
    | ``Std.IterM, _ => throwError iterError
    | ``Char, #[] => return .char
    | ``Unit, #[] | ``PUnit, _ => return .unit
    | ``UInt8, #[] => return .uint 8
    | ``UInt16, #[] => return .uint 16
    | ``UInt32, #[] => return .uint 32
    | ``UInt64, #[] | ``USize, #[] => return .uint 64
    | ``Int8, #[] => return .sint 8
    | ``Int16, #[] => return .sint 16
    | ``Int32, #[] => return .sint 32
    | ``Int64, #[] | ``ISize, #[] => return .sint 64
    | ``Fin, #[_] => return .nat
    | ``Vector, #[a, _] => return .array (← lowerTy fvars a)
    | ``Leanto.Nat53, #[] => return .bounded false
    | ``Leanto.Int53, #[] => return .bounded true
    | ``Subtype, #[a, _] => lowerTy fvars a
    | ``Id, #[a] => lowerTy fvars a
    | ``List, #[a] => return .list (← lowerTy fvars a)
    | ``Array, #[a] => return .array (← lowerTy fvars a)
    | ``ByteArray, #[] => return .array (.uint 8)
    | ``Option, #[a] => return .option (← lowerTy fvars a)
    | ``Except, #[x, a] => return .except (← lowerTy fvars x) (← lowerTy fvars a)
    | ``Prod, #[a, b] | ``MProd, #[a, b] => return .prod (← lowerTy fvars a) (← lowerTy fvars b)
    | ``Std.HashSet, #[k, inst, _] =>
      unless isValueKey (← getEnv) k do
        throwError "`Std.HashSet` of `{k}` is not supported yet: generated sets compare elements by value, so they must be `Nat`, `Int`, `String`, `Char`, `Bool`, `UIntN`, or pairs, structures and enums of those"
      if let some m ← keyBEqError? "`Std.HashSet`" k (some inst) then throwError m
      return .map (← lowerTy fvars k) .unit
    | ``Std.TreeSet, #[k, cmp] =>
      if let some m ← orderedKeyError? k cmp then throwError m
      return .tmap (← lowerTy fvars k) .unit
    | ``Std.TreeMap, #[k, v, cmp] =>
      if let some m ← orderedKeyError? k cmp then throwError m
      let tv ← lowerTy fvars v
      if tv.nullable then
        throwError "`Std.TreeMap` with values of type `{v}` is not supported yet: `none` and an absent key share their generated representation in TypeScript, Python and Ruby (docs/limitations.md)"
      return .tmap (← lowerTy fvars k) tv
    | ``Std.HashMap, #[k, v, inst, _] =>
      unless isValueKey (← getEnv) k do
        throwError "`Std.HashMap` with keys of type `{k}` is not supported yet: generated maps compare keys by value, so keys must be `Nat`, `Int`, `String`, `Char`, `Bool`, `UIntN`, or pairs, structures and enums of those"
      if let some m ← keyBEqError? "`Std.HashMap`" k (some inst) then throwError m
      return .map (← lowerTy fvars k) (← lowerTy fvars v)
    | ``Float, #[] => return .float
    | ``Float32, _ => throwError "`Float32` is not supported: leanto supports `Float` (IEEE-754 binary64) only; a 32-bit float does not round-trip every `Float` value"
    | n, as =>
      if effectTypes.contains n then
        throwError "`{n}` is not allowed in exported code: effects (`IO`, `ST`, …) stay in the host app (docs/design.md §3.6–3.7)"
      if internalTypes.contains n then
        throwError "`{n}` (a Lean runtime type) is not supported"
      let env ← getEnv
      match env.find? n with
      | some (.defnInfo dv) =>
        let val := dv.value.instantiateLevelParams dv.levelParams fn.constLevels!
        lowerTy fvars (mkAppN val as).headBeta
      | some (.inductInfo iv) =>
        let _ ← ensureType n
        let inst := instParams iv
        let args := as.toList.zipIdx.filterMap fun (a, i) => if inst.contains i then none else some a
        let tys ← args.mapM (lowerTy fvars)
        namedTy n tys
      | _ => throwError "unsupported type `{← ppExpr e}`"

end

def ty (e : Expr) : FnM Ty := do
  lowerTy (← get).tyVars e

def tyOfExpr (e : Expr) : FnM Ty := do
  let t ← inferType e
  lowerTy (← get).tyVars t

def detectMonad (m : Expr) : FnM (Option DoMonad) := do
  let m ← whnfR m
  if m.isConstOf ``Id then return some .id
  if m.isConstOf ``Option then return some .option
  if m.isAppOfArity ``Except 1 then
    return some (.except (← ty m.appArg!))
  return none

end Leanto.Lower
