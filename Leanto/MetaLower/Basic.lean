import Lean
import Leanto.IR
import Leanto.Bounded
import Leanto.Impl
import Leanto.Json

/-!
# MetaLower: state, trust checks, naming and type lowering

Part of the Option A (`Meta`/`Expr`) frontend (`Leanto/MetaLower.lean`).
Uses only public `Lean.Meta` APIs — zero imports of `Lean.Compiler.LCNF`.
-/

namespace Leanto.MetaLower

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

partial def sourceLoc? (n : Name) : CoreM (Option SourceLoc) := do
  let env ← getEnv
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
  invariants : List Invariant := []
  deriving Inhabited

structure State where
  types : Std.HashMap Name TypeInfo := {}
  typeOrder : Array Name := #[]
  fnQueue : Array Name := #[]
  fnSeen : NameSet := {}
  usedBy : NameMap Name := {}
  fns : Array FnDecl := #[]
  errors : Array LowerError := #[]
  skip : Name → Bool := fun _ => false
  /-- Functions without loops (for `Leanto.Machine` tree/mutual recursion pass). -/
  plain : Std.HashMap Name (List Stmt × Std.HashMap String Ty) := {}
  /-- Instances of generic functions at nullable type arguments (`_boxed`). -/
  insts : NameMap (Name × Array (Option Expr)) := {}
  instNames : Std.HashMap (Name × Array (Option Expr)) Name := {}
  instVars : NameMap (Array Name) := {}
  tyInstNames : Std.HashMap String Name := {}
  /-- Trusted constants already verified by `checkTrust`. -/
  trusted : NameSet := {}

abbrev M := StateRefT State MetaM

def isUserModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx =>
    let root := env.header.moduleNames[idx.toNat]!.getRoot
    !(root == `Init || root == `Std || root == `Lean || root == `Lake)

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Tightened trust check on kernel constants:
rejects `sorryAx`, custom user `axiom`s, `partial`/`opaque` user defs, and
user `@[implemented_by]` (only exempting Lean's `*.ctorIdx._impl`). -/
partial def checkTrust (n : Name) : M Unit := do
  if (← get).trusted.contains n then return
  modify fun s => { s with trusted := s.trusted.insert n }
  let env ← getEnv
  if n == ``sorryAx then
    throwError "`{n}`: `sorry` (`sorryAx`) is not allowed in exported code or its dependencies"
  match env.find? n with
  | some (.axiomInfo _) =>
    if !standardAxioms.contains n && isUserModule env n then
      throwError "custom axiom `{n}` is not allowed in exported code or its dependencies"
  | some (.opaqueInfo _) =>
    if isUserModule env n then
      throwError "`partial` (and `opaque`) definitions (`{n}`) are not supported: Lean proves nothing about them, so no spec can hold of them"
  | some ci =>
    if isUserModule env n then
      if let some g := Lean.Compiler.implementedByAttr.getParam? env n then
        let isCtorIdx := n.getString! == "ctorIdx" && g.getString! == "_impl"
        unless isCtorIdx do
          throwError "`{n}` has `@[implemented_by {g}]`, which leanto does not support"
      let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      for d in deps do
        if d != n then checkTrust d
  | none => pure ()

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

structure FnState where
  names : Std.HashMap FVarId String := {}
  tys : Std.HashMap FVarId Ty := {}
  tyVars : Std.HashMap FVarId String := {}
  used : Std.HashSet String := {}
  temps : Std.HashSet String := {}
  loops : Bool := false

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

def deliver (d : Dest) (e : Leanto.IR.Expr) : List Stmt :=
  match d with
  | .ret => [.return_ e]
  | .bind n t k => .let_ n t e :: k
  | .assign n k => .assign [(n, e)] :: k
  | .bindExcept n okTy errTy k errExit =>
    match e with
    | .prim "except_ok" [v] => .let_ n okTy v :: k
    | .prim "except_error" [ev] => errExit ev
    | _ =>
      let tmp := s!"_ex_{n}"
      let ev := s!"_err_{n}"
      [.let_ tmp (.except errTy okTy) e,
       .match_ (.var tmp) (.except errTy okTy) [
         .mk "error" [("error", ev)] (errExit (.var ev)),
         .mk "ok" [("ok", n)] k
       ] none]

inductive DoMonad where
  | id
  | except (errTy : Ty)
  deriving BEq

/-! ## Type lowering (directly from kernel `Expr` & `InductiveVal`) -/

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

def effectTypes : List Name := [``IO, ``EIO, ``BaseIO, ``ST, ``EST, ``Task, ``IO.Ref, ``ST.Ref]

mutual
partial def ensureType (n : Name) : M TypeInfo := do
  if let some info := (← get).types[n]? then return info
  let env ← getEnv
  let some (.inductInfo iv) := env.find? n | throwError "not an inductive type: `{n}`"
  if iv.numIndices > 0 then throwError "indexed inductive `{n}` is not supported"
  let inst := instParams iv
  modify fun s => { s with types := s.types.insert n default }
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
  let isStruct := iv.ctors.length == 1 && (getStructureInfo? env n).isSome
  let sFields := (getStructureInfo? env n).map (·.fieldNames) |>.getD #[]
  let mut ctorsInfo : List (Name × List (Option String)) := []
  let mut irCtors : List Ctor := []
  for cname in iv.ctors do
    let some (.ctorInfo cv) := env.find? cname | throwError "missing ctor `{cname}`"
    let (irFields, fieldMap) ← forallTelescope cv.type fun xs _ => do
      let mut fvs : Std.HashMap FVarId String := {}
      let mut tpIdx := 0
      for i in [0:iv.numParams] do
        if inst.contains i then continue
        if let some nm := tparams[tpIdx]? then
          fvs := fvs.insert xs[i]!.fvarId! nm
        tpIdx := tpIdx + 1
      let mut fs : List Field := []
      let mut fmap : List (Option String) := []
      let mut fi := 0
      for i in [iv.numParams:xs.size] do
        let x := xs[i]!
        let ld ← x.fvarId!.getDecl
        if ← isProp ld.type then
          fmap := fmap ++ [none]
        else
          let rawName := if isStruct && fi < sFields.size then sFields[fi]! else ld.userName
          let fname := sanitizeField rawName
          let key := match rawName with | .str _ s => s | _ => fname
          let ft ← lowerTy fvs ld.type
          fs := fs ++ [{ name := fname, ty := ft, key := if key == fname then "" else key }]
          fmap := fmap ++ [some fname]
        fi := fi + 1
      return (fs, fmap)
    let rawCtor := match cname with | .str _ s => s | _ => "mk"
    let cnameId := sanitizeField cname
    irCtors := irCtors ++ [{ name := cnameId, fields := irFields, tag := if rawCtor == cnameId then "" else rawCtor }]
    ctorsInfo := ctorsInfo ++ [(cname, fieldMap)]
  let isEnum := !isStruct && irCtors.all (·.fields.isEmpty) && tparams.isEmpty
  let decl : TypeDecl :=
    if isStruct then .struct n tparams (irCtors.head!.fields)
    else if isEnum then .enum n (irCtors.map (·.name)) (irCtors.map (·.jsonTag))
    else .union n tparams irCtors
  let info : TypeInfo := { decl, numParams := iv.numParams, ctors := ctorsInfo, isStruct, isEnum }
  modify fun s => { s with types := s.types.insert n info, typeOrder := s.typeOrder.push n }
  return info

partial def lowerTy (fvars : Std.HashMap FVarId String) (e : Expr) : M Ty := do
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
    | ``Char, #[] => return .char
    | ``Unit, #[] | ``PUnit, _ => return .unit
    | ``UInt8, #[] => return .uint 8
    | ``UInt16, #[] => return .uint 16
    | ``UInt32, #[] => return .uint 32
    | ``UInt64, #[] | ``USize, #[] => return .uint 64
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
    | ``Std.HashMap, #[k, v, _, _] => return .map (← lowerTy fvars k) (← lowerTy fvars v)
    | ``Std.HashSet, #[k, _, _] => return .map (← lowerTy fvars k) .unit
    | ``Float, _ | ``Float32, _ => throwError "`Float` is not supported: use `Int` cents or fixed-point"
    | n, as =>
      if effectTypes.contains n then
        throwError "`{n}` is not allowed in exported code: effects (`IO`, `ST`, …) stay in the host app"
      let env ← getEnv
      match env.find? n with
      | some (.defnInfo dv) =>
        let val := dv.value.instantiateLevelParams dv.levelParams fn.constLevels!
        lowerTy fvars (mkAppN val as).headBeta
      | some (.inductInfo iv) =>
        let _ ← ensureType n
        let inst := instParams iv
        let args := as.toList.zipIdx.filterMap fun (a, i) => if inst.contains i then none else some a
        return .named n (← args.mapM (lowerTy fvars))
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
  if m.isAppOfArity ``Except 1 then
    return some (.except (← ty m.appArg!))
  return none

end Leanto.MetaLower
