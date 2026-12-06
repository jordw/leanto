import Leanto.Lower.Basic

/-!
# Lowering: types

`lowerTy` (Lean types to IR types and declarations), instance and `BEq`
analysis, and what the JSON decoders check. Part of `Leanto.Lower`
(Leanto/Lower.lean).
-/

namespace Leanto.Lower

open Lean Compiler LCNF
open Leanto.IR (Ty Stmt Arm Field Ctor TypeDecl FnDecl SourceLoc Refine Invariant)

/-! ## Types -/

/-- The positions of the instance-implicit parameters of an inductive type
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

/-- For `BEq T` with `T` a builtin type, the primitive that is its `==`.
Lean sometimes reaches such an instance through a chain of order packages
(`String.instLinearOrderPackage # 0 # 0 # 2`), structures with proof fields
that have no runtime form; the dictionary is then built from the primitive. -/
def nativeBEq? (ty : Expr) : Option String :=
  match ty with
  | .app (.const ``BEq _) (.const t _) =>
    if t == ``String then some "string_eq" else if t == ``Nat then some "nat_eq"
    else if t == ``Int then some "int_eq" else if t == ``Char then some "char_eq"
    else if t == ``Bool then some "bool_eq" else none
  | _ => none

/-- A projection out of one of Lean's order packages (`Std.PreorderPackage`,
`Std.LinearOrderPackage`, …), whose `BEq` is the type's own. -/
def ofOrderPackage (v : Lean.Compiler.LCNF.LetValue .pure) : Bool :=
  match v with
  | .proj tn .. => tn.getPrefix == `Std && tn.getString!.endsWith "Package"
  | _ => false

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
  | .unit => "Unit" | .char => "Char" | .uint b => s!"UInt{b}"
  | .bounded s => if s then "Int53" else "Nat53"
  | .list t => "List" ++ tyTagOf t | .array t => "Array" ++ tyTagOf t
  | .option t => "Option" ++ tyTagOf t
  | .except a b => "Except" ++ tyTagOf a ++ tyTagOf b
  | .prod a b => "Prod" ++ tyTagOf a ++ tyTagOf b
  | .map a b => "Map" ++ tyTagOf a ++ tyTagOf b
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

/-- The iterator state of `String.split` (a `FilterMap` over a
`SplitIterator`) or `String.splitInclusive`, exactly: an iterator built on
one of those (`(s.split p).map f`) is not one. -/
def isSplitIter (α : Expr) : Bool :=
  α.getAppFn.isConstOf ``String.Slice.SplitInclusiveIterator ||
    (α.getAppFn.isConstOf ``Std.Iterators.Types.FilterMap &&
      (α.getAppArgs[0]?.map (·.getAppFn.isConstOf ``String.Slice.SplitIterator)).getD false)

/-! ## What decoders check (docs/limitations.md, "JSON codecs")

`Fin n` lowers to `.nat`, `Vector α n` to `.array α`, and proof fields are
erased: the refinements are proofs, which generated code has no use for.
A decoder, though, builds values from untrusted JSON, and must not build one
Lean has not: code proved safe for every `Fin 3` would index out of bounds
with a `7`. So each field keeps what its type refines (`IR.Refine`: a
literal bound or size), and each constructor its propositions
(`IR.Invariant`: proof fields, and bounds that depend on another field),
which the decoder decides with a function generated from `decide p`. -/

/-- A natural number literal `b` stands for, if leanto can compute it
(closed: no parameter or field in it). -/
def natValue? (b : Expr) : MetaM (Option Nat) := do
  let b ← instantiateMVars b
  if b.hasFVar || b.hasLooseBVars || b.hasMVar then return none
  if let some n ← (Meta.evalNat b).run then return some n
  let b ← Meta.whnf b
  if let some n := b.rawNatLit? then return some n
  return none

/-- What a decoder must check of a value of kernel type `e` (lowered as `t`)
beyond `t`; an error when it cannot (a bound it cannot compute, a subtype
inside another type). -/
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
  | _, _, .named m tys =>
    let some (.inductInfo iv) := (← getEnv).find? n | return .ok .plain
    let inst := instParams iv
    let as := as.toList.zipIdx.filterMap fun (a, i) => if inst.contains i then none else some a
    if m == n && as.length == tys.length then return ← args (as.zip tys)
    -- a copy at other arguments (`namedTy`): only if nothing is refined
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

/-- `{type ++ field}_ok` (`_ok2`, … if taken): the function deciding a
constructor's invariant about `field`. -/
def checkName (base : Name) (field : String) : CoreM Name := do
  let mut n := base.str s!"{field}_ok"
  let mut i := 2
  while (← getEnv).contains n do
    n := base.str s!"{field}_ok{i}"
    i := i + 1
  return n

/-- The invariants of constructor `cv` of type `ty` (IR constructor name
`ctor`), and the refinements of its data fields (`fields`, as `ctorFields`
gives them: `none` for a proof). Adds the functions deciding them to the
environment (`T.<field>_ok`, `Bool`-valued, over the fields they read). -/
def ctorChecks (ty : Name) (ctor : String) (cv : ConstructorVal) (isStruct : Bool)
    (fields : List (Option (Name × Field))) : CoreM (List (Option (Name × Field)) × List Invariant) := do
  let loc (field : Name) : CoreM (Option SourceLoc) := do
    if let some l ← sourceLoc? (if isStruct then ty ++ field else cv.name) then return some l
    sourceLoc? ty
  let (fs, pending) ← Meta.MetaM.run' <| Meta.forallTelescope cv.type fun xs _ => do
    let params := xs.extract 0 cv.numParams
    let xs := xs.extract cv.numParams xs.size
    if xs.size != fields.length then
      throwError "internal: `{cv.name}` has {xs.size} fields, its LCNF type {fields.length}"
    let mut out := #[]
    -- (field, proposition as printed, the value of the check or why there is none)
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
        let vty ← Meta.MetaM.run' (Meta.inferType value)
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

/-- Lower an LCNF type. `bvars` names the type parameters bound outside it
(innermost first); `fvars` names type parameters introduced as fvars. -/
partial def lowerTy (fvars : Std.HashMap FVarId String) (bvars : List String) (e : Expr) : M Ty := do
  let go := lowerTy fvars bvars
  match e with
  | .bvar i => match bvars[i]? with
    | some n => return .var n
    | none => throwError "unexpected type `{e}`"
  | .fvar id => match fvars[id]? with
    | some n => return .var n
    | none => throwError "type depends on a value (dependent types are not supported)"
  | .forallE .. =>
    let mut e := e
    let mut bvs := bvars
    let mut acc := #[]
    while true do
      match e with
      | .forallE _ d b _ =>
        acc := acc.push (← lowerTy fvars bvs d)
        bvs := "_" :: bvs
        e := b
      | _ => break
    return .fn acc.toList (← lowerTy fvars bvs e)
  | _ =>
    let fn := e.getAppFn
    let as := e.getAppArgs
    if fn.isSort then throwError "types as values (`{e}`) are not supported"
    let some n := fn.constName? | throwError "unsupported type `{e}`"
    match n, as with
    | ``Nat, #[] => return .nat
    | ``Int, #[] => return .int
    | ``Bool, #[] => return .bool
    | ``Decidable, #[_] => return .bool
    | ``String, #[] => return .string
    -- a slice is its contents: only the functions that see the contents are
    -- mapped (`take`, `dropPrefix?`, `trimAscii`, `copy`, …; see
    -- `sliceFns`), and its underlying string and bounds are rejected
    -- (`slicePositionsError`)
    | ``String.Slice, #[] => return .string
    -- a position is its UTF-8 byte offset (a slice's from the slice's start;
    -- the proof that it is valid is erased): `Leanto.Impl`, "Positions"
    | ``String.Pos.Raw, #[] | ``String.Pos, #[_] | ``String.Slice.Pos, #[_] => return .nat
    -- the pieces of `split`/`splitInclusive`, which only `toList` and
    -- `toArray` take apart (`splitIterOp?`)
    | ``Std.Iter, #[α, β] =>
      if isSplitIter α then return .list (← go β)
      throwError "unsupported type `{e}`"
    | ``Char, #[] => return .char
    | ``Unit, #[] | ``PUnit, _ => return .unit
    | ``UInt8, #[] => return .uint 8
    | ``UInt16, #[] => return .uint 16
    | ``UInt32, #[] => return .uint 32
    | ``UInt64, #[] => return .uint 64
    -- a `UInt64` (64-bit platforms), except the index of a `for` loop over
    -- an array, a `Nat` (`loopIndexVars`)
    | ``USize, #[] => return .uint 64
    -- `Fin n` is its value, `Vector α n` its array: the bound and the size
    -- are proofs about them, erased
    | ``Fin, #[_] => return .nat
    | ``Vector, #[a, _] => return .array (← go a)
    | ``Leanto.Nat53, #[] => return .bounded false
    | ``Leanto.Int53, #[] => return .bounded true
    -- `{x // p x}` (from `attach`, for recursion through a nested type):
    -- the value, its proof erased
    | ``Subtype, #[a, _] => go a
    | ``List, #[a] => return .list (← go a)
    | ``Array, #[a] => return .array (← go a)
    | ``ByteArray, #[] => return .array (.uint 8)
    | ``Option, #[a] => return .option (← go a)
    | ``Except, #[x, a] => return .except (← go x) (← go a)
    | ``Prod, #[a, b] => return .prod (← go a) (← go b)
    | ``Std.HashSet, #[k, _, _] =>
      unless isValueKey (← getEnv) k do
        throwError "`Std.HashSet` of `{k}` is not supported yet: generated sets compare elements by value, so they must be `Nat`, `Int`, `String`, `Char`, `Bool`, `UIntN`, or pairs, structures and enums of those"
      if let some m ← Meta.MetaM.run' (keyBEqError? "`Std.HashSet`" k) then throwError m
      return .map (← go k) .unit
    | ``Std.HashMap, #[k, v, _, _] =>
      unless isValueKey (← getEnv) k do
        throwError "`Std.HashMap` with keys of type `{k}` is not supported yet: generated maps compare keys by value, so keys must be `Nat`, `Int`, `String`, `Char`, `Bool`, `UIntN`, or pairs, structures and enums of those"
      if let some m ← Meta.MetaM.run' (keyBEqError? "`Std.HashMap`" k) then throwError m
      return .map (← go k) (← go v)
    | ``lcErased, _ => throwError "proofs and propositions have no runtime type"
    | ``lcAny, _ => throwError "type depends on a value (dependent types are not supported)"
    | ``Float, _ | ``Float32, _ => throwError "`Float` is not supported: use `Int` cents or fixed-point"
    | n, as =>
      let env ← getEnv
      if effectTypes.contains n then
        throwError "`{n}` is not allowed in exported code: effects (`IO`, `ST`, …) stay in the host app (docs/design.md §3.6–3.7)"
      if internalTypes.contains n then
        throwError "`{n}` (a Lean runtime type) is not supported"
      let some (.inductInfo iv) := env.find? n | throwError "unsupported type `{e}`"
      ensureType n
      -- arguments for instance parameters (`[BEq K]`) are not part of the type
      let inst := instParams iv
      let args := as.toList.zipIdx.filterMap fun (a, i) => if inst.contains i then none else some a
      let tys ← args.mapM go
      namedTy n tys
where
  /-- User type `n` at `tys`. A field `Option α` of a type instantiated with
  a nullable `α` is a boxed `Option`, which generic code over the type does
  not box: such an instantiation is a type of its own, a copy of `n` at those
  arguments (`n._boxed.<types>`), as for functions (`instCall?`). -/
  namedTy (n : Name) (tys : List Ty) : M Ty := do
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
    -- the holes of the shapes are type parameters of the copy, after the
    -- type's own: `Holder (Option Nat)` and `Holder (Option β)` are both
    -- `Holder._boxed.OptionT`, which nominal languages need (`instCall?`)
    return .named (← ensureTypeInst n ps key holes.size) (rest ++ holes.toList)
  /-- The shape of nullable type `t` (`instCall?`): `Option (Option Nat)` →
  `Option (Option #i)`, with `Nat` pushed to `holes`. -/
  tyShape (t : Ty) (holes : Array Ty) : Ty × Array Ty :=
    match t with
    | .option a =>
      if a.nullable then
        let (a', hs) := tyShape a holes
        (.option a', hs)
      else (.option (.var s!"#{holes.size}"), holes.push a)
    | t => (t, holes)
  /-- The copy of user type `n` (parameters `ps`) at `key`, whose shapes have
  `nHoles` holes `#0`, `#1`, …. -/
  ensureTypeInst (n : Name) (ps : List String) (key : List (Option Ty)) (nHoles : Nat) : M Name := do
    let k := s!"{n}|{reprStr key}"
    if let some m := (← get).tyInstNames[k]? then return m
    let ps' := (ps.zip key).filterMap fun (p, k) => if k.isNone then some p else none
    -- the copy's names for the holes: distinct from its other parameters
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
    -- the copy boxes values its checks (generic code) would read unboxed,
    -- and its field types may be copies too, with other arguments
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
  /-- A field type after substitution: its user types at nullable arguments
  are copies too. -/
  normTy : Ty → M Ty
    | .named n as => do namedTy n (← as.mapM normTy)
    | .fn as r => do return .fn (← as.mapM normTy) (← normTy r)
    | .list t => do return .list (← normTy t)
    | .array t => do return .array (← normTy t)
    | .option t => do return .option (← normTy t)
    | .except a b => do return .except (← normTy a) (← normTy b)
    | .prod a b => do return .prod (← normTy a) (← normTy b)
    | .map a b => do return .map (← normTy a) (← normTy b)
    | t => pure t
  typeParams (n : Name) : M (List String) := do
    return match (← get).types[n]? with
      | some { decl := .struct _ ps _, .. } | some { decl := .union _ ps _, .. } => ps
      | _ => []
  /-- Whether a field of user type `n` wraps type parameter `p` in `Option`,
  directly or through another user type. -/
  optionParam (n : Name) (p : String) (seen : List Name := []) : M Bool := do
    let fields : List Field := match (← get).types[n]? with
      | some { decl := .struct _ _ fs, .. } => fs
      | some { decl := .union _ _ cs, .. } => cs.flatMap (·.fields)
      | _ => []
    for f in fields do
      if ← wraps n p (n :: seen) f.ty then return true
    return false
  wraps (n : Name) (p : String) (seen : List Name) : Ty → M Bool
    | .option (.var q) => return q == p
    | .option t | .list t | .array t => wraps n p seen t
    | .except a b | .prod a b | .map a b => do return (← wraps n p seen a) || (← wraps n p seen b)
    | .fn as r => do
      for a in r :: as do
        if ← wraps n p seen a then return true
      return false
    | .named m ts => do
      for t in ts do
        if ← wraps n p seen t then return true
      if seen.contains m then return false
      for (q, t) in (← typeParams m).zip ts do
        if t == .var p && (← optionParam m q seen) then return true
      return false
    | _ => return false
  /-- Lower the declaration of user type `n` once. -/
  ensureType (n : Name) : M Unit := do
    if (← get).types.contains n then return
    let env ← getEnv
    let some (.inductInfo iv) := env.find? n | throwError "`{n}` is not an inductive type"
    if iv.numIndices > 0 then throwError "indexed inductive types are not supported: `{n}`"
    -- mutual and nested inductives need nothing special: a constructor's type
    -- names the other types of its block and `List T`, `Array T`, … as
    -- written (Lean's auxiliary types for nested ones live only in its
    -- recursors), and each type is lowered on demand like any other
    -- reserve the name (recursive types refer to themselves); undone on error
    modify fun s => { s with types := s.types.insert n default }
    try ensureTypeBody n iv
    catch e =>
      modify fun s => { s with types := s.types.erase n }
      throw e
  ensureTypeBody (n : Name) (iv : InductiveVal) : M Unit := do
    let env ← getEnv
    let mut params : List String := []
    let mut ctors : List (Name × List (Option String)) := []
    let mut irCtors : List Ctor := []
    let mut invariants : List Invariant := []
    for c in iv.ctors do
      let some (.ctorInfo cv) := env.find? c | throwError "constructor `{c}` not found"
      let ty ← Meta.MetaM.run' (toLCNFType cv.type)
      let (ps, fields) ← ctorFields cv.numParams ty
      checkDistinct s!"fields of `{if iv.ctors.length == 1 then n else c}`"
        (fields.filterMap id |>.map fun (o, f) => (o, f.name))
      let ctorName := localBase (Name.mkSimple c.getString!)
      let (fields, invs) ← ctorChecks n (if isStructure env n then "" else ctorName) cv (isStructure env n) fields
      invariants := invariants ++ invs
      params := ps
      ctors := ctors ++ [(c, fields.map (·.map (·.2.name)))]
      irCtors := irCtors ++ [{ name := ctorName, fields := fields.filterMap (·.map (·.2)), tag := c.getString! }]
    checkDistinct s!"constructors of `{n}`"
      (iv.ctors.map fun c => (Name.mkSimple c.getString!, localBase (Name.mkSimple c.getString!)))
    let isStruct := isStructure env n
    let isEnum := !isStruct && params.isEmpty && irCtors.all (·.fields.isEmpty)
    -- an enum's decoder reads a constructor name: nothing to check against
    if isEnum then
      invariants := invariants.map fun i => { i with check := .error "a constructor of an enum-like type (no data fields) has nothing it could be checked against" }
    let decl :=
      if isStruct then .struct n params (irCtors.head!.fields)
      else if isEnum then .enum n (irCtors.map (·.name)) (irCtors.map (·.jsonTag))
      else .union n params irCtors
    modify fun s => { s with
      types := s.types.insert n { decl, numParams := iv.numParams, ctors, isStruct, isEnum, invariants }
      typeOrder := s.typeOrder.push n }
  /-- Generated code names fields and constructors by `localBase` of their
  Lean names, which is not injective (`a'` and `a_` are both `a_`), and the
  backends then convert case (`fooBar` and `foo_bar` are both `foo_bar` in
  Ruby, Python and Rust, `FooBar` in Go). Reject a type where two of them
  would collide: equal once underscores are dropped and case is ignored. -/
  checkDistinct (what : String) (names : List (Name × String)) : M Unit := do
    let key (s : String) : String := String.ofList (s.toList.filter (· != '_') |>.map Char.toLower)
    let mut seen : Std.HashMap String (Name × String) := {}
    for (orig, ir) in names do
      if let some (prev, prevIr) := seen[key ir]? then
        if prevIr == ir then
          throwError "{what}: `{prev}` and `{orig}` would both be named `{ir}` in generated code; rename one of them"
        else
          throwError "{what}: `{prev}` and `{orig}` differ only in case or underscores, which generated Ruby, Python, Rust and Go names do not keep apart; rename one of them"
      seen := seen.insert (key ir) (orig, ir)
  /-- Type parameter names and fields (`none` = proof, else the Lean name and
  the field) of a constructor type. -/
  ctorFields (numParams : Nat) (ty : Expr) : M (List String × List (Option (Name × Field))) := do
    let mut bvs : List String := []
    let mut ps : List String := []
    let mut fields : List (Option (Name × Field)) := []
    let mut e := ty
    let mut i := 0
    while true do
      match e with
      | .forallE b d body bi =>
        if i < numParams then
          -- an instance parameter (`[BEq K]`) is not a type parameter: the
          -- instance reaches functions as their own argument
          if bi.isInstImplicit then
            bvs := "_" :: bvs
          else
            let p := localBase b
            ps := ps ++ [p]
            bvs := p :: bvs
        else if d.isErased then
          fields := fields ++ [none]
          bvs := "_" :: bvs
        else
          -- JSON keys are Lean's names, as `Leanto.EncodeJson` writes them
          let key := Leanto.EncodeJson.Deriving.key b
          fields := fields ++ [some (b, { name := localBase b, ty := ← lowerTy {} bvs d, key })]
          bvs := "_" :: bvs
        e := body
        i := i + 1
      | _ => break
    return (ps, fields)

end Leanto.Lower
