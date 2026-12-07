import Leanto.MetaLower.Basic
import Leanto.MetaLower.Prims
import Leanto.MetaLower.Do
import Leanto.IR.Simplify
import Leanto.Unrecurse
import Leanto.Machine

/-!
# MetaLower: expression and function lowering

Lowers Lean functions from public `Meta` equations (`getUnfoldEqnFor?`) and
kernel `Expr` into `Leanto.IR.FnDecl`, unfolding `match_1` / `_sparseCasesOn_*`
into `T.casesOn` / non-recursive `T.rec`.

Uses only public `Lean.Meta` APIs.
-/

namespace Leanto.MetaLower

open Lean Meta
open Leanto.IR (Ty Lit Stmt Arm Field Ctor TypeDecl FnDecl SourceLoc)

/-! ## Erased types and helper predicates -/

/-- Whether a kernel type `t` has no runtime representation (`Prop`, `Sort`,
type- or prop-returning arrows like `α → Prop`, or prop-only typeclasses like
`LT`, `LE`, `Membership`). -/
partial def isErasedType (t : Expr) : MetaM Bool := do
  if ← isProp t then return true
  let t ← whnfR t
  if t.isSort then return true
  if t.isForall then
    return ← forallTelescope t fun _ b => isErasedType b
  match t.getAppFn.constName? with
  | some ``LT | some ``LE | some ``Membership | some ``HasSubset | some ``HasSSubset
  | some ``Dvd | some ``HasEquiv => return true
  | _ => return false

def isErasedArg (e : Expr) : MetaM Bool := do
  if ← isProp e then return true
  let t ← inferType e
  isErasedType t

def isRecursor (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.recInfo _) => true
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

/-- An inductive whose constructors take no arguments (and no parameters):
an enum in every backend. `Bool` is the host's own boolean. -/
def isEnumLike (env : Environment) (tn : Name) : Bool :=
  tn != ``Bool && match env.find? tn with
  | some (.inductInfo iv) =>
    iv.numParams == 0 && iv.numIndices == 0 && iv.ctors.all fun c =>
      match env.find? c with
      | some (.ctorInfo cv) => cv.numFields == 0
      | _ => false
  | _ => false

/-- `T` if `ty` is `DecidableEq T`, or `(a b : T) → Decidable (a = b)`. -/
def decEqOf? (t : Expr) : Option Expr :=
  match t with
  | .app (.const ``DecidableEq _) a => some a
  | .forallE _ a (.forallE _ b (.app (.const ``Decidable _)
      (.app (.app (.app (.const ``Eq _) _) (.bvar 1)) (.bvar 0))) _) _ =>
    if a == b then some a else none
  | _ => none

/-- For `BEq T` with `T` a builtin type, the primitive that is its `==`.
Lean sometimes reaches such an instance through `Std.*Package` order packages,
structures with `Prop`/`LT` fields that have no runtime form. -/
def nativeBEq? (t : Expr) : MetaM (Option (Expr × String)) := do
  let t ← whnfR t
  match t with
  | .app (.const ``BEq _) elemTy =>
    let elemTy' ← whnfR elemTy
    match elemTy'.getAppFn.constName? with
    | some ``String => return some (elemTy', "string_eq")
    | some ``Nat => return some (elemTy', "nat_eq")
    | some ``Int => return some (elemTy', "int_eq")
    | some ``Char => return some (elemTy', "char_eq")
    | some ``Bool => return some (elemTy', "bool_eq")
    | some ``UInt8 => return some (elemTy', "uint8_eq")
    | some ``UInt16 => return some (elemTy', "uint16_eq")
    | some ``UInt32 => return some (elemTy', "uint32_eq")
    | some ``UInt64 | some ``USize => return some (elemTy', "uint64_eq")
    | some ``Leanto.Nat53 => return some (elemTy', "n53_eq")
    | some ``Leanto.Int53 => return some (elemTy', "i53_eq")
    | _ => return none
  | _ => return none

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

/-! ## Fallback primitive tables (complementing `Prims.lookupPrim?`) -/

def extraPrims : List (Name × String) := [
  (``Leanto.Nat53.instDecidableLt, "n53_lt"), (``Leanto.Nat53.instDecidableLe, "n53_le"),
  (``Leanto.Int53.instDecidableLt, "i53_lt"), (``Leanto.Int53.instDecidableLe, "i53_le"),
  (``instDecidableEqNat, "nat_eq"),
  (``instDecidableEqString, "string_eq"), (``String.Slice.beq, "string_eq"),
  (``String.decidableLT, "string_lt"),
  (``Bool.Internal.and, "bool_and"), (``Bool.Internal.or, "bool_or"), (``Bool.Internal.not, "bool_not"),
  (``instDecidableEqBool, "bool_eq"),
  (``instDecidableNot, "bool_not"), (``instDecidableAnd, "bool_and"), (``instDecidableOr, "bool_or"),
  (``List.filterMapTR, "list_filter_map"), (``List.getLast?, "list_last"),
  (``List.appendTR, "list_append"), (``List.lengthTR, "list_length"),
  (``List.mapTR, "list_map"), (``List.filterTR, "list_filter"),
  (``List.takeTR, "list_take"), (``List.replicateTR, "list_replicate"),
  (``List.zipWithTR, "list_zip_with"), (``List.eraseIdxTR, "list_erase_idx"),
  (``List.MergeSort.Internal.mergeSortTR, "list_merge_sort"),
  (``List.mergeSort, "list_merge_sort"),
  (``List.foldr, "list_foldr"), (``List.foldrTR, "list_foldr"),
  (``List.mapIdx, "list_map_idx"), (``Array.mapIdx, "list_map_idx"),
  (``List.zipIdx, "list_zip_idx"), (``List.zipIdxTR, "list_zip_idx"), (``Array.zipIdx, "list_zip_idx"),
  (``List.getD, "array_get_d"),
  (``Array.toListAppend, "list_append"), (``List.toArrayAux, "array_to_list_aux"),
  (``Array.getInternal, "array_get"),
  (``Array.usize, "array_size"), (``Array.uget, "array_get"),
  (``Array.map, "list_map"), (``Array.append, "list_append"), (``Array.isEmpty, "list_is_empty"),
  (``Array.reverse, "list_reverse"), (``Array.back?, "list_last"),
  (``Array.all, "array_all"), (``Array.any, "array_any"), (``Array.foldl, "array_foldl"),
  (``Array.filter, "array_filter"), (``Array.find?, "list_find"),
  (``Array.modify, "array_modify"), (``Array.eraseIdx!, "array_erase_idx_bang"),
  (``Array.eraseIdx, "list_erase_idx"), (``Array.eraseIdxIfInBounds, "list_erase_idx"),
  (``Array.replicate, "list_replicate"), (``Array.range, "list_range"),
  (``Char.ofNatAux, "char_of_nat"), (``Char.val, "char_val"),
  (``Char.instDecidableLt, "char_lt"), (``Char.instDecidableLe, "char_le"),
  (``instDecidableEqChar, "char_eq"),
  (``String.toListImpl, "string_to_list"), (``String.toList, "string_to_list"),
  (``String.mk, "string_of_list"), (``String.ofList, "string_of_list"),
  (``String.push, "string_push"), (``String.singleton, "string_singleton"),
  (``String.toUTF8, "string_to_utf8"), (``String.toByteArray, "string_to_utf8"),
  (``ByteArray.foldl, "array_foldl"), (``ByteArray.size, "array_size"),
  (`Int.instDecidableEq, "int_eq"), (`instDecidableEqInt, "int_eq")
]

def uintPrimsTable : List (Name × String) := Id.run do
  let mut out := #[]
  for (tyName, bits) in [(`UInt8, 8), (`UInt16, 16), (`UInt32, 32), (`UInt64, 64), (`USize, 64)] do
    for (op, p) in [("add", "add"), ("sub", "sub"), ("mul", "mul"), ("div", "div"), ("mod", "mod"),
        ("land", "and"), ("lor", "or"), ("xor", "xor"), ("shiftLeft", "shl"), ("shiftRight", "shr"),
        ("complement", "not"), ("decEq", "eq"), ("decLt", "lt"), ("decLe", "le"), ("toNat", "to_nat"),
        ("ofNat", "of_nat"), ("ofNatLT", "of_nat")] do
      out := out.push (tyName ++ Name.mkSimple op, s!"uint{bits}_{p}")
    out := out.push (`Nat ++ Name.mkSimple s!"to{tyName}", s!"uint{bits}_of_nat")
    out := out.push (Name.mkSimple s!"instDecidableEq{tyName}", s!"uint{bits}_eq")
  return out.toList

def uintConv? (n : Name) : Option (Nat × Nat) :=
  let ws := [(`UInt8, 8), (`UInt16, 16), (`UInt32, 32), (`UInt64, 64), (`USize, 64)]
  ws.findSome? fun (a, wa) => ws.findSome? fun (b, wb) =>
    if a != b && n == a.str s!"to{b}" then some (wa, wb) else none

def primLookup? (n : Name) : Option String :=
  lookupPrim? n <|> extraPrims.lookup n <|> uintPrimsTable.lookup n

/-! ## HashMap, HashSet, Typed & Boxed Primitives -/

def mapKeyTypes : List Name :=
  [``Nat, ``Int, ``String, ``Char, ``Bool, ``UInt8, ``UInt16, ``UInt32, ``UInt64,
   ``Leanto.Nat53, ``Leanto.Int53]

partial def isValueKey (env : Environment) (k : Expr) (fuel : Nat := 8) : Bool :=
  match fuel, k.getAppFn.constName? with
  | 0, _ | _, none => false
  | fuel + 1, some n =>
    if mapKeyTypes.contains n then true
    else if n == ``Prod then k.getAppArgs.all (isValueKey env · fuel)
    else match env.find? n with
      | some (.inductInfo iv) =>
        !iv.isRec && iv.numIndices == 0 && iv.numParams == 0 && !iv.ctors.isEmpty &&
        iv.ctors.all fun c => match env.find? c with
          | some (.ctorInfo cv) =>
            cv.numFields == 0 || (iv.ctors.length == 1 &&
              (fieldTypes cv.type).all (isValueKey env · fuel))
          | _ => false
      | some (.defnInfo dv) => k.getAppArgs.isEmpty && isValueKey env dv.value fuel
      | _ => false
where
  fieldTypes : Expr → List Expr
    | .forallE _ d b _ => if b.hasLooseBVars then [mkConst `«dependent»] else d :: fieldTypes b
    | _ => []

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
    return if isUserModule env c || c == ``BEq.mk then some inst else none
  if kn == ``Prod then
    let #[a, b] := k.getAppArgs | return some inst
    let #[_, _, ia, ib] := inst.getAppArgs | return some inst
    unless c == ``instBEqProd do return some inst
    if let some bad ← nonValueBEq? a ia fuel' then return some bad
    return ← nonValueBEq? b ib fuel'
  match env.find? kn with
  | some (.defnInfo dv) =>
    nonValueBEq? (dv.value.instantiateLevelParams dv.levelParams k.getAppFn.constLevels!) inst fuel'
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

def keyBEqError? (what : String) (k : Expr) (inst? : Option Expr := none) : MetaM (Option MessageData) := do
  let inst ← match inst? with
    | some i => pure i
    | none =>
      try Meta.synthInstance (← Meta.mkAppM ``BEq #[k])
      catch _ => return none
  let some bad ← nonValueBEq? k inst | return none
  let bad := if bad.getAppFn.isConst && !bad.isAppOf ``BEq.mk then m!"`{bad}`"
    else m!"(a hand-written `BEq.mk …`)"
  return some m!"{what} with keys of type `{← ppExpr k}` is not supported: its `BEq` instance {bad} is not equality by value (generated maps and sets compare keys field by field, like `deriving BEq` or `deriving DecidableEq`). Derive the instance, or key the map by a value that keeps only the fields that matter"

def mapPrims : List (Name × String) := [
  (``Std.HashMap.insert, "map_insert"), (``Std.HashMap.get?, "map_get"),
  (``Std.HashMap.get, "map_get_present"),
  (``Std.HashMap.getD, "map_get_d"), (``Std.HashMap.contains, "map_contains"),
  (``Std.HashMap.erase, "map_erase"), (``Std.HashMap.size, "map_size"),
  (``Std.HashMap.isEmpty, "map_is_empty"), (``Std.HashMap.insertIfNew, "map_insert_if_new"),
  (``Std.HashMap.alter, "map_alter"), (``Std.HashMap.modify, "map_modify"),
  (``Std.HashMap.union, "map_union"), (``Std.HashMap.inter, "map_inter"),
  (``Std.HashMap.diff, "map_diff"), (``Std.HashMap.filter, "map_filter"),
  (``Std.HashMap.all, "map_all"), (``Std.HashMap.any, "map_any"),
  (``Std.HashMap.ofList, "map_of_list"), (``Std.HashMap.ofArray, "map_of_list"),
  (``Std.HashMap.insertMany, "map_insert_many"),
  (``Std.DHashMap.Internal.Raw₀.Const.get?, "map_get"),
  (``Std.DHashMap.Internal.Raw₀.Const.get, "map_get_present"),
  (``Std.DHashMap.Internal.Raw₀.Const.getD, "map_get_d"),
  (``Std.DHashMap.Internal.Raw₀.contains, "map_contains"),
  (``Std.DHashMap.Internal.Raw₀.insertIfNew, "map_insert_if_new"),
  (``Std.DHashMap.Internal.Raw₀.insert, "map_insert"),
  (``Std.DHashMap.Internal.Raw₀.erase, "map_erase"),
  (``Std.DHashMap.contains, "map_contains"),
  (``Std.DHashMap.Const.get?, "map_get"),
  (``Std.DHashMap.Const.get, "map_get_present"),
  (``Std.DHashMap.Const.getD, "map_get_d"),
  (``Std.DHashMap.insert, "map_insert"),
  (``Std.DHashMap.insertIfNew, "map_insert_if_new"),
  (``Std.DHashMap.erase, "map_erase"),
  (``Std.DHashMap.size, "map_size"),
  (``Std.DHashMap.isEmpty, "map_is_empty")
]

def setPrims : List (Name × String × Bool) := [
  (``Std.HashSet.insert, "map_insert", true), (``Std.HashSet.contains, "map_contains", false),
  (``Std.HashSet.erase, "map_erase", false), (``Std.HashSet.size, "map_size", false),
  (``Std.HashSet.isEmpty, "map_is_empty", false),
  (``Std.HashSet.emptyWithCapacity, "map_empty", false),
  (``Std.HashSet.union, "map_union", false), (``Std.HashSet.inter, "map_inter", false),
  (``Std.HashSet.diff, "map_diff", false), (``Std.HashSet.filter, "set_filter", false),
  (``Std.HashSet.all, "set_all", false), (``Std.HashSet.any, "set_any", false),
  (``Std.HashSet.beq, "set_eq", false), (``Std.HashSet.ofList, "set_of_list", false),
  (``Std.HashSet.ofArray, "set_of_list", false), (``Std.HashSet.insertMany, "set_insert_many", false)
]

def arrayArgOps : List String := ["map_of_list", "map_insert_many", "set_of_list", "set_insert_many"]

def setOrdered : List Name := [``Std.HashSet.toList, ``Std.HashSet.toArray, ``Std.HashSet.fold,
  ``Std.HashSet.foldM, ``Std.HashSet.forM, ``Std.HashSet.forIn, ``Std.HashSet.partition]

def mapOrdered : List Name := [``Std.HashMap.toList, ``Std.HashMap.toArray, ``Std.HashMap.fold,
  ``Std.HashMap.foldM, ``Std.HashMap.keys, ``Std.HashMap.keysArray, ``Std.HashMap.values,
  ``Std.HashMap.valuesArray, ``Std.HashMap.forM, ``Std.HashMap.forIn, ``Std.HashMap.partition]

def iterOps : List (Name × String) := [
  (``Std.HashSet.toList, "map_keys"), (``Std.HashMap.keys, "map_keys"),
  (``Std.HashMap.toList, "map_to_list"), (``Std.HashMap.values, "map_values")
]

def orderBlindMaps : List (Name × Nat) := [
  (``List.map, 3), (``List.mapTR, 3), (``List.filter, 2),
  (``List.filterTR, 2), (``List.filterMap, 3), (``List.filterMapTR, 3)
]

def orderBlindSinks : List (Name × Nat) := [
  (``Std.HashSet.ofList, 3), (``Std.HashSet.insertMany, 6),
  (``List.length, 1), (``List.lengthTR, 1), (``List.any, 1), (``List.all, 1),
  (``List.contains, 2), (``List.elem, 3), (``List.isEmpty, 1)
]

def typedPrims : List (Name × List Name × String) := [
  (``List.sum, [``Nat, ``Int], "list_sum"),
  (``List.contains, [``Nat, ``Int, ``String, ``Char, ``Bool], "list_contains"),
  (``Array.contains, [``Nat, ``Int, ``String, ``Char, ``Bool], "list_contains"),
  (``List.elem, [``Nat, ``Int, ``String, ``Char, ``Bool], "list_elem")
] ++ mapPrims.map fun (n, op) => (n, [], op)

def typedPrimOf? (env : Environment) (n : Name) (args : Array Expr) : MetaM (Option String) := do
  let some (_, tys, op) := typedPrims.find? (·.1 == n) | return none
  let some t := args[0]? | return none
  let t ← whnfR t
  if tys.isEmpty then
    return if isValueKey env t then some op else none
  let some c := t.constName? | return none
  return if tys.contains c then some op else none

def badCollection? (n : Name) (args : Array Expr) : MetaM (Option Expr) := do
  let rho := if n == ``Std.HashSet.insertMany then args[3]?
    else if n == ``Std.HashMap.insertMany then args[4]? else none
  match rho with
  | some t =>
    let t ← whnfR t
    if t.isAppOf ``List || t.isAppOf ``Array then return none else return some t
  | none => return none

def listOfCollection (n : Name) (args : Array Expr) (vs : List Leanto.IR.Expr) : MetaM (List Leanto.IR.Expr) := do
  let rho := if n == ``Std.HashSet.insertMany then args[3]?
    else if n == ``Std.HashMap.insertMany then args[4]? else none
  let isArr ← do
    if n == ``Std.HashMap.ofArray || n == ``Std.HashSet.ofArray then pure true
    else match rho with
      | some t => pure ((← whnfR t).isAppOf ``Array)
      | none => pure false
  if isArr then
    match vs.reverse with
    | xs :: rest => return (Leanto.IR.Expr.prim "array_to_list" [xs] :: rest).reverse
    | [] => return vs
  else return vs

/-! ## Nested Option Boxing & Shape-Keyed Instantiation -/

def boxedPrims : List String :=
  ["list_find", "list_head", "list_last", "option_get_d", "list_filter_map", "map_get", "map_alter"]

def boxAgnosticPrims : List String := ["option_is_some", "option_is_none"]

partial def optionBVars (e : Expr) (depth : Nat := 0) (acc : List Nat := []) : List Nat :=
  match e with
  | .app (.const ``Option _) (.bvar k) => if k < depth then (depth - 1 - k) :: acc else acc
  | .app f a => optionBVars a depth (optionBVars f depth acc)
  | .forallE _ d b _ | .lam _ d b _ => optionBVars b (depth + 1) (optionBVars d depth acc)
  | .mdata _ e => optionBVars e depth acc
  | _ => acc

def nullableArg (t : Expr) : FnM Bool := do
  try return (← ty t).nullable catch _ => return false

def boxedOp (n : Name) (args : Array Expr) (op : String) : FnM String := do
  let some ci := (← getEnv).find? n | return op
  let mut boxed := #[]
  for i in (optionBVars ci.type).eraseDups do
    if let some t := args[i]? then
      if ← nullableArg t then boxed := boxed.push (i, t)
  let some (_, t) := boxed[0]? | return op
  if boxAgnosticPrims.contains op then return op
  if op == "option_map" then
    let side := match boxed.any (·.1 == 0), boxed.any (·.1 == 1) with
      | true, true => "both" | true, false => "in" | _, _ => "out"
    return s!"option_map_boxed_{side}"
  if boxedPrims.contains op then return op ++ "_boxed"
  throwError "`{n}` with type argument `{← ppExpr t}` is not supported yet: its result would nest `Option`s"

partial def tyTag : Expr → String
  | .const ``PUnit _ | .const ``Unit _ => "Unit"
  | .const (.str _ s) _ => String.ofList (s.toList.filter Char.isAlphanum)
  | .app f a => tyTag f ++ tyTag a
  | .mdata _ e => tyTag e
  | _ => "T"

partial def optionDepth (t : Expr) : Nat :=
  match t.consumeMData with
  | .app (.const ``Option _) a => optionDepth a + 1
  | _ => 0

def maxShapeDepth : Nat := 8

partial def nullableShape (t : Expr) (holes : Array FVarId) : FnM (Expr × Array FVarId) := do
  let t' ← whnfR t.consumeMData
  match t' with
  | .app (.const ``Option us) a =>
    if ← nullableArg a then
      let (a', holes) ← nullableShape a holes
      return (.app (.const ``Option us) a', holes)
    let id ← mkFreshFVarId
    return (.app (.const ``Option us) (.fvar id), holes.push id)
  | .const ``PUnit _ | .const ``Unit _ => return (.const ``Unit [], holes)
  | _ => return (t', holes)

/-- Shape-keyed generic function instantiation for nullable type arguments (`Option`, `Unit`).
Produces `n._boxed.<shape>` in `State.insts` and `State.instVars`. -/
def instCall? (n : Name) (args : Array Expr) : FnM (Option Name) := do
  let mut key : Array (Option Expr) := #[]
  let mut any := false
  let mut holes : Array FVarId := #[]
  for a in args do
    let isTypeArg ← do
      if ← isProp a then pure false
      else
        try
          let aty ← whnfR (← inferType a)
          pure aty.isSort
        catch _ => pure false
    if isTypeArg then
      if ← nullableArg a then
        any := true
        let (sh, hs) ← nullableShape a holes
        holes := hs
        key := key.push (some sh)
      else key := key.push none
    else key := key.push none
  unless any do return none
  while key.back? == some none do key := key.pop
  if key.any (·.any (optionDepth · > maxShapeDepth)) then
    throwError "calling `{n}` with a type argument nesting more than {maxShapeDepth} `Option`s is not supported: in TypeScript, Ruby and Python each depth of nested `Option` needs its own copy of `{n}`, and a function that calls itself at a deeper `Option` (polymorphic recursion) would need one for every depth"
  let fvs := key.foldl (fun acc t? => match t? with | some t => fvarsInOrder t acc | none => acc) #[]
  let st ← get
  let mut names := #[]
  for id in fvs do
    if holes.contains id then
      names := names.push `t
    else if st.tyVars.contains id then
      let nm ← match (← getLCtx).find? id with
        | some ld => pure ld.userName.eraseMacroScopes
        | none => pure `α
      names := names.push nm
    else
      throwError "calling `{n}` at a type that depends on a local value is not supported"
  let eraseLevels (e : Expr) : Expr := e.replace fun
    | .const ``PUnit _ => some (.const ``Unit [])
    | .const c us => some (.const c (us.map fun _ => Level.zero))
    | .sort .zero => some (.sort Level.zero)
    | .sort _ => some (.sort Level.one)
    | _ => none
  key := key.map (·.map fun t => eraseLevels (t.abstract (fvs.map Expr.fvar)))
  if let some m := (← getThe State).instNames[(n, key)]? then return some m
  let named := names.map fun nm => Expr.const (Name.mkSimple (localBase nm).capitalize) []
  let tag := String.join (key.toList.filterMap (·.map fun t => tyTag (t.instantiateRev named)))
  let mut m := (n.str "_boxed").str tag
  let mut i := 2
  while (← getThe State).insts.contains m do
    m := (n.str "_boxed").str s!"{tag}{i}"
    i := i + 1
  modifyThe State fun s => { s with
    insts := s.insts.insert m (n, key),
    instNames := s.instNames.insert (n, key) m,
    instVars := s.instVars.insert m names }
  return some m

/-! ## String, Slice, Pos & `!` accessor helpers -/

def slicePositionsError : MessageData :=
  m!"a `String.Slice`'s underlying string and its bounds in that string (`str`, `startInclusive`, `endExclusive`, `Slice.Pos.str`) are not supported: leanto represents a slice by its contents. Positions within the slice (`startPos`, `endPos`, `find?`, `Pos.get`, …) work, and `copy` gives the contents"

def stringPatternFn? (n : Name) : Option (String × Nat × Nat × Option Nat) :=
  if n.getPrefix != `String && n.getPrefix != ``String.Slice then none else
  match n with
  | .str _ x =>
    let base : Option String := match x with
      | "takeWhile" => some "TakeWhile" | "dropWhile" => some "DropWhile"
      | "takeEndWhile" => some "TakeEndWhile" | "dropEndWhile" => some "DropEndWhile"
      | "dropPrefix?" => some "DropPrefix?" | "dropSuffix?" => some "DropSuffix?"
      | "dropPrefix" => some "DropPrefix" | "dropSuffix" => some "DropSuffix"
      | "startsWith" => some "StartsWith" | "endsWith" => some "EndsWith"
      | "contains" | "any" => some "Contains" | "all" => some "All"
      | "replace" => some "Replace"
      | _ => none
    base.map fun b => match b with
      | "Contains" => (b, 4, 5, none)
      | "Replace" => (b, 6, 7, some 9)
      | _ => (b, 1, 2, none)
  | _ => none

def stringPlainFn? (n : Name) : Option (Option Name) :=
  let both (x : String) : Bool := n == Name.mkStr `String x || n == Name.mkStr ``String.Slice x
  if both "take" then some (some ``Leanto.Impl.stringTake)
  else if both "drop" then some (some ``Leanto.Impl.stringDrop)
  else if both "takeEnd" then some (some ``Leanto.Impl.stringTakeEnd)
  else if both "dropEnd" then some (some ``Leanto.Impl.stringDropEnd)
  else if both "trimAscii" then some (some ``Leanto.Impl.stringTrimAscii)
  else if both "trimAsciiStart" then some (some ``Leanto.Impl.stringTrimAsciiStart)
  else if both "trimAsciiEnd" then some (some ``Leanto.Impl.stringTrimAsciiEnd)
  else if n == ``String.Slice.copy || n == ``String.Slice.toString || n == ``String.toSlice then some none
  else none

inductive PosFn where
  | prim (op : String)
  | impl (f : Name)
  | arg (i : Nat)
  | atEnd
  | eq
  | next
  | atEndRaw
  | zero

def posFns : List (Name × PosFn) := [
  (``String.utf8ByteSize, .prim "string_utf8_size"), (``String.Slice.utf8ByteSize, .prim "string_utf8_size"),
  (``String.rawEndPos, .prim "string_utf8_size"), (``String.Slice.rawEndPos, .prim "string_utf8_size"),
  (``String.endPos, .prim "string_utf8_size"), (``String.Slice.endPos, .prim "string_utf8_size"),
  (``String.startPos, .zero), (``String.Slice.startPos, .zero),
  (``String.Pos.Raw.get, .prim "string_get"), (``String.get, .prim "string_get"),
  (``String.Pos.Raw.get', .prim "string_get"), (``String.get', .prim "string_get"),
  (``String.decodeChar, .prim "string_get"),
  (``String.Pos.get, .prim "string_get"), (``String.Slice.Pos.get, .prim "string_get"),
  (``String.Pos.Raw.isValid, .prim "string_is_valid"), (``String.Pos.Raw.isValidForSlice, .prim "string_is_valid"),
  (``String.Pos.Raw.prev, .prim "string_prev"), (``String.prev, .prim "string_prev"),
  (``String.Pos.Raw.extract, .prim "string_extract"), (``String.extract, .prim "string_extract"),
  (``String.Pos.Raw.get?, .impl ``Leanto.Impl.rawGet?), (``String.get?, .impl ``Leanto.Impl.rawGet?),
  (``String.Pos.Raw.get!, .impl ``Leanto.Impl.rawGetBang), (``String.get!, .impl ``Leanto.Impl.rawGetBang),
  (``String.Pos.Raw.next, .next), (``String.next, .next),
  (``String.Pos.Raw.next', .next), (``String.next', .next),
  (``String.Pos.Raw.atEnd, .atEndRaw), (``String.atEnd, .atEndRaw),
  (``String.Pos.next, .next), (``String.Slice.Pos.next, .next), (``String.Slice.Pos.nextFast, .next),
  (``String.Pos.get?, .impl ``Leanto.Impl.posGet?), (``String.Slice.Pos.get?, .impl ``Leanto.Impl.posGet?),
  (``String.Pos.get!, .impl ``Leanto.Impl.posGetBang), (``String.Slice.Pos.get!, .impl ``Leanto.Impl.posGetBang),
  (``String.Pos.next?, .impl ``Leanto.Impl.posNext?), (``String.Slice.Pos.next?, .impl ``Leanto.Impl.posNext?),
  (``String.Pos.next!, .impl ``Leanto.Impl.posNextBang), (``String.Slice.Pos.next!, .impl ``Leanto.Impl.posNextBang),
  (``String.Pos.prev, .prim "string_prev"), (``String.Slice.Pos.prev, .prim "string_prev"),
  (``String.Pos.prev?, .impl ``Leanto.Impl.posPrev?), (``String.Slice.Pos.prev?, .impl ``Leanto.Impl.posPrev?),
  (``String.Pos.prev!, .impl ``Leanto.Impl.posPrevBang), (``String.Slice.Pos.prev!, .impl ``Leanto.Impl.posPrevBang),
  (``String.pos?, .impl ``Leanto.Impl.pos?), (``String.Slice.pos?, .impl ``Leanto.Impl.pos?),
  (``String.pos!, .impl ``Leanto.Impl.posBang), (``String.Slice.pos!, .impl ``Leanto.Impl.posBang),
  (``String.pos, .arg 0), (``String.Slice.pos, .arg 0),
  (``String.Pos.toSlice, .arg 0), (``String.Pos.ofToSlice, .arg 0),
  (``String.instDecidableEqPos, .eq), (``String.Slice.instDecidableEqPos, .eq),
  (``instDecidableEqRaw, .eq),
  (``String.instDecidableIsAtEnd, .atEnd), (``String.instDecidableIsAtEnd_1, .atEnd),
  (``String.sliceFrom, .impl ``Leanto.Impl.sliceFrom), (``String.Slice.sliceFrom, .impl ``Leanto.Impl.sliceFrom),
  (``String.sliceTo, .impl ``Leanto.Impl.sliceTo), (``String.Slice.sliceTo, .impl ``Leanto.Impl.sliceTo),
  (``String.slice, .prim "string_extract"), (``String.Slice.slice, .prim "string_extract"),
  (``String.Slice.mk, .prim "string_extract"),
  (``String.slice?, .impl ``Leanto.Impl.slice?), (``String.Slice.slice?, .impl ``Leanto.Impl.slice?),
  (``String.slice!, .impl ``Leanto.Impl.sliceBang), (``String.Slice.slice!, .impl ``Leanto.Impl.sliceBang)
]

def stringSearchFn? (n : Name) : Option (String × Nat × List Nat) :=
  match n with
  | ``String.find? | ``String.Slice.find? => some ("stringFind?", 0, [4, 5])
  | ``String.find | ``String.Slice.find => some ("stringFind", 0, [4, 5])
  | ``String.revFind? => some ("stringRevFind?", 0, [4, 5])
  | ``String.Slice.revFind? => some ("stringRevFind?", 3, [4, 5])
  | ``String.Pos.find | ``String.Slice.Pos.find => some ("posFind", 0, [4, 5, 6])
  | ``String.Pos.revFind? | ``String.Slice.Pos.revFind? => some ("posRevFind?", 0, [4, 5, 6])
  | ``String.split | ``String.Slice.split => some ("stringSplit", 0, [3, 4])
  | ``String.splitInclusive | ``String.Slice.splitInclusive => some ("stringSplitInclusive", 0, [2, 3])
  | _ => none

def isSplitIter (α : Expr) : Bool :=
  α.getAppFn.isConstOf ``String.Slice.SplitInclusiveIterator ||
    α.getAppFn.isConstOf ``String.Slice.SplitIterator ||
    (α.getAppFn.isConstOf ``Std.Iterators.Types.FilterMap &&
      (α.getAppArgs[0]?.map (·.getAppFn.isConstOf ``String.Slice.SplitIterator)).getD false)

def splitIterOp? (n : Name) (args : Array Expr) : MetaM Bool := do
  if n != ``Std.Iter.toList && n != ``Std.Iter.toArray then return false
  if let some α := args[0]? then
    if isSplitIter (← whnfR α) then return true
  if let some it := args[3]? then
    let itFn := it.consumeMData.getAppFn.constName?
    if itFn == some ``String.split || itFn == some ``String.Slice.split ||
       itFn == some ``String.splitInclusive || itFn == some ``String.Slice.splitInclusive then
      return true
  return false

def bangOps : List (Name × String × Bool) := [
  (``List.get!Internal, "list_get_bang", false),
  (``Array.get!Internal, "list_get_bang", true),
  (``Array.eraseIdx!, "array_erase_idx_bang", true),
  (``Array.set!, "array_set", true)
]

/-- Extract the exact panic message Lean prints when `!` accessor `n` panics. -/
def bangMessage (n : Name) : CoreM String := do
  let env ← getEnv
  let some v := (env.find? n).bind (·.value?) | return "Error: index out of bounds"
  let lit? (e : Expr) : Option String := match e with | .lit (.strVal s) => some s | _ => none
  let isMsg (e : Expr) := e.isAppOfArity ``panicWithPosWithDecl 7 &&
    (e.getAppArgs.extract 2 7).all fun a => (lit? a).isSome || a.nat?.isSome
  let aux := v.getUsedConstants.filterMap fun c => if n.isPrefixOf c then (env.find? c).bind (·.value?) else none
  let found := (#[v] ++ aux).findSome? (·.find? isMsg)
  match found with
  | some e =>
    let as := e.getAppArgs
    let str (i : Nat) := (lit? as[i]!).getD ""
    let num (i : Nat) := as[i]!.nat?.getD 0
    return s!"PANIC at {str 3} {str 2}:{num 4}:{num 5}: {str 6}"
  | none => return "Error: index out of bounds"

/-! ## Typeclass and matcher reduction -/

/-- Constants that should NOT be unfolded by `reduceClassApp` because `Expr.lean`
handles them directly as primitives, monad combinators, or redirects. -/
def stopClassUnfold (c : Name) : Bool :=
  (primLookup? c).isSome ||
  (uintConv? c).isSome ||
  (posFns.lookup c).isSome ||
  (stringPlainFn? c).isSome ||
  (stringPatternFn? c).isSome ||
  (stringSearchFn? c).isSome ||
  (bangOps.find? (·.1 == c)).isSome ||
  (mapPrims.lookup c).isSome ||
  (setPrims.find? (·.1 == c)).isSome ||
  (typedPrims.find? (·.1 == c)).isSome ||
  c == ``Bind.bind || c == ``Pure.pure || c == ``ForIn.forIn || c == ``ForIn'.forIn' ||
  c == ``MonadExcept.throw || c == ``MonadExceptOf.throw || c == ``SeqRight.seqRight ||
  c == ``SeqLeft.seqLeft || c == ``Functor.map ||
  c == ``Std.HashMap.emptyWithCapacity || c == ``Std.HashSet.emptyWithCapacity ||
  c == ``Std.HashMap.mk || c == ``Std.HashSet.mk ||
  c == ``panic || c == ``panicCore || c == ``panicWithPosWithDecl ||
  c == ``Decidable.decide || c == ``decide ||
  c == ``Decidable.isTrue || c == ``Decidable.isFalse || c == ``Decidable.intro ||
  c == ``instDecidableTrue || c == ``instDecidableFalse

/-- Count occurrences of loose `bvar idx` in `e`. -/
partial def countLooseBVar (idx : Nat) : Expr → Nat
  | .bvar i => if i == idx then 1 else 0
  | .app f a => countLooseBVar idx f + countLooseBVar idx a
  | .lam _ d b _ | .forallE _ d b _ => countLooseBVar idx d + countLooseBVar (idx + 1) b
  | .letE _ t v b _ => countLooseBVar idx t + countLooseBVar idx v + countLooseBVar (idx + 1) b
  | .mdata _ e | .proj _ _ e => countLooseBVar idx e
  | _ => 0

/-- Beta-reduce `mkAppN f args`, binding non-trivial value arguments used more than
once in a `letE` instead of duplicating them (prevents exponential blowup in e.g.
`max (f l) (f r)` or `compare (f x) (g y)`). -/
partial def safeBetaN (f : Expr) (args : Array Expr) : MetaM Expr := do
  let rec go (cur : Expr) (i : Nat) : MetaM Expr := do
    if h : i < args.size then
      let a := args[i]
      match cur.consumeMData with
      | .lam nm t b _ =>
        let isTrivial := a.isFVar || a.isLit || a.isConst || (← isErasedType t)
        if isTrivial || countLooseBVar 0 b ≤ 1 then
          go (b.instantiate1 a) (i + 1)
        else
          let rest ← withLocalDeclD nm t fun x => do
            let inner ← go (b.instantiate1 x) (i + 1)
            return inner.abstract #[x]
          return .letE nm t a rest false
      | _ => return mkAppN cur (args.extract i args.size)
    else
      return cur
  go f 0

/-- Builtin `Max.max` / `Min.min` primitive when applied to `Nat`, `Nat53`, or `Int53`
with a standard library instance. -/
def builtinMinMax? (env : Environment) (c : Name) (args : Array Expr) : MetaM (Option String) := do
  if c != ``Max.max && c != ``Min.min then return none
  let some tArg := args[0]? | return none
  let some instArg := args[1]? | return none
  if instArg.hasFVar then return none
  if let some ic := instArg.getAppFn.constName? then
    if isUserModule env ic then return none
  let t ← whnfR tArg
  let isMax := c == ``Max.max
  match t.getAppFn.constName? with
  | some ``Nat => return some (if isMax then "nat_max" else "nat_min")
  | some ``Leanto.Nat53 => return some (if isMax then "n53_max" else "n53_min")
  | some ``Leanto.Int53 => return some (if isMax then "i53_max" else "i53_min")
  | _ => return none

/-- Unfold concrete typeclass projections (`HAdd.hAdd`, `BEq.beq`, `Ord.compare`,
`Max.max`, `GetElem.getElem`, `GetElem?.getElem?`, `Decidable` instances, …)
until the head is a concrete implementation (`Nat.add`, `instBEqBallot.beq`, …)
or a polymorphic dictionary projection on a free variable. -/
partial def reduceClassApp (e : Expr) (fuel : Nat := 32) : MetaM Expr := do
  if fuel == 0 then return e
  let e := e.consumeMData
  if e.isAppOf ``OfNat.ofNat then return e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if let .proj s idx st := fn then
    if s == ``Std.HashMap || s == ``Std.HashSet || s == ``String.Slice ||
       s == ``Prod || s == ``MProd || s == ``Subtype || s == ``Fin || s == ``Array || s == ``Vector then
      return e
    -- Don't reduce projections on a bare fvar (polymorphic dictionary parameter)
    if st.consumeMData.isFVar then return e
    let st' ← reduceClassApp st (fuel - 1)
    let stW ← whnfR st'
    if let some v ← reduceProj? (.proj s idx stW) then
      let reduced ← safeBetaN v args
      return ← reduceClassApp reduced (fuel - 1)
    return e
  let some c := fn.constName? | return e
  if stopClassUnfold c then return e
  let env ← getEnv
  if (← builtinMinMax? env c args).isSome then return e
  if isEnumLike env c then return e
  -- Don't unfold a DecidableEq instance on an enum-like inductive
  if let some (.const tn _) := (env.find? c).bind (decEqOf? ·.type) then
    if isEnumLike env tn then return e
  let isClassProj := env.isProjectionFn c && match env.getProjectionFnInfo? c with
    | some info => isClass env info.ctorName.getPrefix
    | none => false
  let shouldUnfold := isClassProj ||
    c == ``bne || c == ``GT.gt || c == ``GE.ge || c == ``LT.lt || c == ``LE.le ||
    c == ``Max.max || c == ``Min.min || c == ``maxOfLe || c == ``minOfLe ||
    c == ``Ord.compare || c == ``compare || c == ``compareOfLessAndEq || c == ``compareOfLessAndBEq ||
    c == ``ToString.toString || c == ``EmptyCollection.emptyCollection ||
    c == ``GetElem.getElem || c == ``GetElem?.getElem? || c == ``GetElem?.getElem! ||
    c == ``HAdd.hAdd || c == ``Add.add || c == ``HSub.hSub || c == ``Sub.sub ||
    c == ``HMul.hMul || c == ``Mul.mul || c == ``HDiv.hDiv || c == ``Div.div ||
    c == ``HMod.hMod || c == ``Mod.mod || c == ``HPow.hPow || c == ``Pow.pow ||
    c == ``HAnd.hAnd || c == ``AndOp.and || c == ``HOr.hOr || c == ``OrOp.or ||
    c == ``HXor.hXor || c == ``XorOp.xor ||
    c == ``HShiftLeft.hShiftLeft || c == ``ShiftLeft.shiftLeft ||
    c == ``HShiftRight.hShiftRight || c == ``ShiftRight.shiftRight ||
    c == ``Neg.neg || c == ``Complement.complement ||
    c == ``Append.append || c == ``HAppend.hAppend ||
    c == ``Inhabited.default || c == ``Zero.zero || c == ``One.one ||
    c == ``Union.union || c == ``Inter.inter || c == ``SDiff.sdiff ||
    c == ``Coe.coe || c == ``CoeT.coe || c == ``CoeHTCT.coe ||
    c == ``CoeHead.coe || c == ``CoeTail.coe || c == ``CoeOut.coe ||
    c == ``NatCast.natCast || c == ``IntCast.intCast ||
    c == `Array.getElem? || c == `Array.getElem! ||
    c == ``decidableGetElem? || c == `decidableGetElem! ||
    c.getString!.startsWith "inst"
  if !shouldUnfold then return e
  if isClassProj then
    if let some info := env.getProjectionFnInfo? c then
      let some instArg := args[info.numParams]? | return e
      let instHead := instArg.consumeMData.getAppFn
      if instArg.consumeMData.isFVar then return e
      if let .proj _ _ st := instHead then
        if st.consumeMData.isFVar then return e
      if let some v ← unfoldDefinition? (mkAppN fn (args.take (info.numParams + 1))) then
        let reduced ← safeBetaN v (args.drop (info.numParams + 1))
        if reduced != e then
          return ← reduceClassApp reduced (fuel - 1)
      return e
  if c.getString!.startsWith "inst" && isUserModule env c && args.isEmpty then
    return e
  if let some ci := env.find? c then
    if let some val := ci.value? then
      let val := val.instantiateLevelParams ci.levelParams fn.constLevels!
      let v' ← safeBetaN val args
      if v' != e then return ← reduceClassApp v' (fuel - 1)
  return e

/-- Unfold a `match_1` or `_sparseCasesOn_*` one step cleanly. -/
def unfoldMatcher? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if let some mapp ← matchMatcherApp? e then
    let mci ← getConstInfo mapp.matcherName
    if let some v := mci.value? then
      let val := v.instantiateLevelParams mci.levelParams e.getAppFn.constLevels!
      return some (mkAppN val e.getAppArgs).headBeta
  let some c := e.getAppFn.constName? | return none
  if c.getString!.startsWith "_sparseCasesOn" || c.getString!.startsWith "match_" then
    let ci ← getConstInfo c
    if let some v := ci.value? then
      let val := v.instantiateLevelParams ci.levelParams e.getAppFn.constLevels!
      return some (mkAppN val e.getAppArgs).headBeta
  return none

/-- Count non-erased value arrows in `t` (uninstantiated parameter type). -/
def countValueArrows (t : Expr) : MetaM Nat := do
  if ← isErasedType t then return 0
  forallTelescopeReducing t fun xs _ => do
    let mut n := 0
    for x in xs do
      let ld ← x.fvarId!.getDecl
      if !(← isErasedType ld.type) then n := n + 1
    return n

/-- Apply an IR function value `fv` of IR type `fnTy` to `vs`, eta-expanding
for partial application and chaining `.apply` for over-application. -/
partial def applyIrFn (fv : Leanto.IR.Expr) (fnTy : Ty) (vs : List Leanto.IR.Expr) : FnM Leanto.IR.Expr := do
  if vs.isEmpty then return fv
  match fnTy with
  | .fn ps r =>
    if vs.length == ps.length then
      return .apply fv vs
    else if vs.length > ps.length then
      applyIrFn (.apply fv (vs.take ps.length)) r (vs.drop ps.length)
    else
      let mut xs := #[]
      for t in ps.drop vs.length do
        xs := xs.push (← fresh `a, t)
      return .lambda xs.toList r [.return_ (.apply fv (vs ++ xs.toList.map (.var ·.1)))]
  | _ => return .apply fv vs

/-- Curry a lowered argument `e` if the callee's declared parameter expects `applied`
arguments (`α → β` at `β := Nat → Nat`) while `e` takes more (`Nat → Nat → Nat`). -/
def curryIrArg (applied : Nat) (e : Leanto.IR.Expr) (argTy : Ty) : FnM Leanto.IR.Expr := do
  if applied == 0 then return e
  match argTy with
  | .fn ps r =>
    if ps.length > applied then
      match e with
      | .lambda lps lr lb =>
        if lps.length == ps.length then
          return .lambda (lps.take applied) (.fn (ps.drop applied) lr)
            [.return_ (.lambda (lps.drop applied) lr lb)]
      | _ => pure ()
      let mut first := #[]
      for pt in ps.take applied do first := first.push (← fresh `a, pt)
      let mut rest := #[]
      for pt in ps.drop applied do rest := rest.push (← fresh `b, pt)
      let call := Leanto.IR.Expr.apply e ((first ++ rest).toList.map (.var ·.1))
      return .lambda first.toList (.fn (ps.drop applied) r)
        [.return_ (.lambda rest.toList r [.return_ call])]
    else return e
  | _ => return e

/-- Check whether `e` is `T.ctorIdx a` or `getObjTagNat T a` for an inductive `T`. -/
def ctorIdxExpr? (env : Environment) (e : Expr) : Option (Name × Expr) :=
  let e := e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn.constName?, args with
  | some ``getObjTagNat, #[.const tn _, a] =>
    if (env.find? tn).any (· matches .inductInfo _) then some (tn, a) else none
  | some (.str tn "ctorIdx"), #[a] =>
    if (env.find? tn).any (· matches .inductInfo _) then some (tn, a) else none
  | _, _ => none

/-! ## Main expression lowering -/

mutual

partial def normHead (e : Expr) (fuel : Nat := 32) : FnM Expr := do
  if fuel == 0 then return e
  let e := e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  if let some c := fn.constName? then
    let peelAt (arity idx : Nat) : FnM (Option Expr) := do
      if args.size >= arity then
        let inner := mkAppN args[idx]! (args.extract arity args.size)
        return some (← normHead inner.headBeta (fuel - 1))
      else return none
    if c == ``Id.run then if let some r ← peelAt 2 1 then return r
    if c == ``id then if let some r ← peelAt 2 1 then return r
    if c == ``cast then if let some r ← peelAt 4 3 then return r
    if c == ``Eq.mp then if let some r ← peelAt 4 3 then return r
    if c == ``Eq.mpr then if let some r ← peelAt 4 3 then return r
    if c == ``Eq.rec || c == ``Eq.ndrec || c == ``Eq.ndrec_symm then
      if args.size >= 6 then
        let inner := mkAppN args[3]! (args.extract 6 args.size)
        return ← normHead inner.headBeta (fuel - 1)
      else if args.size == 5 then
        return ← normHead args[3]! (fuel - 1)
    if c == ``Eq.recOn then if let some r ← peelAt 6 5 then return r
    if c == ``Eq.casesOn then if let some r ← peelAt 6 5 then return r
    if c == ``Decidable.decide || c == ``decide then if let some r ← peelAt 2 1 then return r
    if c == ``Decidable.intro then if let some r ← peelAt 3 1 then return r
    if c == ``decidable_of_iff || c == ``decidable_of_iff' then if let some r ← peelAt 4 3 then return r
    if c == ``decidable_of_decidable_of_iff || c == ``decidable_of_decidable_of_eq then
      if let some r ← peelAt 4 2 then return r
    if c == ``Subtype.mk then if let some r ← peelAt 4 2 then return r
    if c == ``Subtype.val then if let some r ← peelAt 3 2 then return r
    if c == ``Fin.mk then if let some r ← peelAt 3 1 then return r
    if c == ``Fin.val then if let some r ← peelAt 2 1 then return r
    if c == ``Vector.mk then if let some r ← peelAt 4 2 then return r
    if c == ``Vector.toArray then if let some r ← peelAt 3 2 then return r
    if c == ``Array.mk then if let some r ← peelAt 2 1 then return r
    if c == ``Array.toList then if let some r ← peelAt 2 1 then return r
    if c == ``List.attach || c == ``Array.attach then if let some r ← peelAt 2 1 then return r
    if c == ``List.attachWith || c == ``Array.attachWith then if let some r ← peelAt 4 1 then return r
    if c == ``List.unattach || c == ``Array.unattach then if let some r ← peelAt 3 2 then return r
    if c == ``Std.HashMap.inner || c == ``Std.DHashMap.inner then if let some r ← peelAt 5 4 then return r
    if c == ``Std.HashSet.inner then if let some r ← peelAt 4 3 then return r
  let e' ← reduceClassApp e
  if e' != e then return ← normHead e' (fuel - 1)
  return e

/-- Apply constant `n` (with levels `lvls`) to `args`, building the full
application with `mk`. Eta-expands partial applications, chains over-applications,
curries higher-order arguments, and skips erased / `skipParam` parameters. -/
partial def applyConst (n : Name) (lvls : List Level) (args : Array Expr)
    (mk : List Leanto.IR.Expr → Leanto.IR.Expr)
    (skipParam : Nat → Expr → BinderInfo → Bool := fun _ _ _ => false)
    (orderFreePos? : Option Nat := none) : FnM (List Stmt × Leanto.IR.Expr) := do
  let ci ← getConstInfo n
  let constTy := ci.type.instantiateLevelParams ci.levelParams lvls
  let paramMeta ← forallTelescopeReducing constTy fun xs _ => do
    let mut out := #[]
    for x in xs, i in [0:xs.size] do
      let ld ← x.fvarId!.getDecl
      let erased ← isErasedType ld.type
      let skipped := erased || skipParam i ld.type ld.binderInfo
      let applied ← if skipped then pure 0 else countValueArrows ld.type
      out := out.push (skipped, applied)
    return out
  let arity := paramMeta.size
  let takeN := min args.size arity
  let mut pre : List Stmt := []
  let mut vs : List Leanto.IR.Expr := []
  for i in [0:takeN] do
    let (skipped, applied) := paramMeta[i]!
    if skipped then continue
    let a := args[i]!
    let (p, v) ←
      if orderFreePos? == some i then lowerOrderFreeVal a
      else lowerVal a
    let v ← if applied > 0 then do
        let aty ← try tyOfExpr a catch _ => pure .unit
        curryIrArg applied v aty
      else pure v
    pre := pre ++ p
    vs := vs ++ [v]
  if args.size == arity then
    return (pre, mk vs)
  if args.size > arity then
    let base := mk vs
    let baseTy ← tyOfExpr (mkAppN (.const n lvls) (args.extract 0 arity))
    let (preExtra, extraVs) ← lowerValueArgs (args.extract arity args.size)
    let res ← applyIrFn base baseTy extraVs
    return (pre ++ preExtra, res)
  -- Partial application: `args.size < arity`
  let remTy ← instantiateForall constTy args
  let remCount := arity - args.size
  forallBoundedTelescope remTy (some remCount) fun remXs retTyExpr => do
    let mut ps : List (String × Ty) := []
    for x in remXs, j in [0:remXs.size] do
      let ld ← x.fvarId!.getDecl
      let i := args.size + j
      let (skipped, _) := paramMeta[i]?.getD (false, 0)
      if skipped || (← isErasedType ld.type) then continue
      let t ← ty ld.type
      let nm ← fresh ld.userName
      ps := ps ++ [(nm, t)]
    let ret ← ty retTyExpr
    if ps.isEmpty then
      return (pre, mk vs)
    return (pre, .lambda ps ret [.return_ (mk (vs ++ ps.map (.var ·.1)))])

/-- Lower `e` in an order-free position (`HashSet.ofList (s.toList.map f)`,
`m.keys.length`, etc.), allowing `iterOps` through `orderBlindMaps`. -/
partial def lowerOrderFreeVal (e : Expr) : FnM (List Stmt × Leanto.IR.Expr) := do
  let e ← normHead e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if let some c := fn.constName? then
    if let some op := iterOps.lookup c then
      -- Extract the table argument (last value argument)
      let (pre, vs) ← lowerValueArgs (args.extract (args.size - 1) args.size)
      if let [m] := vs then
        return (pre, .prim op [m])
    if let some pos := orderBlindMaps.lookup c then
      if let some op := primLookup? c then
        let op' ← boxedOp c args op
        return ← applyConst c fn.constLevels! args (.prim op') (orderFreePos? := some pos)
  lowerVal e

/-- Lower a `HashMap`/`HashSet`/typed primitive, dropping `[BEq]`/`[Hashable]`/`[Add]`/`[Zero]`
instance arguments, checking key `BEq` instances, and handling `Array` collection args. -/
partial def lowerTablePrim (n : Name) (lvls : List Level) (args : Array Expr) (op : String)
    (withUnit := false) : FnM (List Stmt × Leanto.IR.Expr) := do
  if let some t ← badCollection? n args then
    throwError "`{n}` from a `{← ppExpr t}` is not supported: only a `List` or an `Array` (inserting another table's elements depends on its order)"
  let ci ← getConstInfo n
  -- Check `BEq` instance argument on map/set ops
  if !op.startsWith "list_" then
    let mut tyWalk := ci.type.instantiateLevelParams ci.levelParams lvls
    for a in args do
      match tyWalk with
      | .forallE _ d b _ =>
        if d.isAppOf ``BEq then
          if let some k := args[0]? then
            let k ← whnfR k
            if !k.hasFVar && !a.hasFVar then
              if let some m ← keyBEqError? s!"`{n}`" k (some a) then throwError m
        tyWalk := b.instantiate1 a
      | _ => break
  let skipInst (_ : Nat) (d : Expr) (bi : BinderInfo) : Bool :=
    bi.isInstImplicit || d.isAppOf ``BEq || d.isAppOf ``Hashable ||
    d.isAppOf ``Add || d.isAppOf ``Zero || d.isAppOf ``ForIn
  let arrArg := arrayArgOps.contains op
  let (pre, res) ← applyConst n lvls args (fun vs =>
    .prim op (if withUnit then vs ++ [.lit .unit] else vs)) (skipParam := skipInst)
  if arrArg then
    match res with
    | .prim p vs =>
      let vs' ← listOfCollection n args vs
      return (pre, .prim p vs')
    | other => return (pre, other)
  return (pre, res)

/-- Lower string position & search functions (`posFns`, `stringSearchFn?`, `splitIterOp?`). -/
partial def lowerPosConst? (n : Name) (lvls : List Level) (args : Array Expr) :
    FnM (Option (List Stmt × Leanto.IR.Expr)) := do
  if n == ``String.Pos.Raw.mk || n == ``String.Pos.mk || n == ``String.Slice.Pos.mk then
    return some (← applyConst n lvls args fun vs => vs.getLast?.getD (.lit (.nat 0)))
  if let some f := posFns.lookup n then
    let r ← match f with
      | .prim op => applyConst n lvls args (.prim op)
      | .impl g =>
        queueFn g (some (← read).self)
        applyConst n lvls args (.call g)
      | .arg i => applyConst n lvls args fun vs => vs.reverse[i]?.getD (.lit .unit)
      | .atEnd => applyConst n lvls args fun vs => match vs with
        | [s, p] => .prim "nat_eq" [p, .prim "string_utf8_size" [s]]
        | vs => .prim "nat_eq" vs
      | .eq => applyConst n lvls args fun vs => .prim "nat_eq" (vs.drop (vs.length - 2))
      | .zero => applyConst n lvls args fun _ => .lit (.nat 0)
      | .next =>
        queueFn ``Char.utf8Size (some (← read).self)
        applyConst n lvls args fun vs => match vs with
          | [s, p] => .prim "nat_add" [p, .call ``Char.utf8Size [.prim "string_get" [s, p]]]
          | vs => .prim "nat_add" vs
      | .atEndRaw => applyConst n lvls args fun vs => match vs with
        | [s, p] => .prim "nat_le" [.prim "string_utf8_size" [s], p]
        | vs => .prim "nat_le" vs
    return some r
  if let some (op, ti, pos) := stringSearchFn? n then
    let some ρRaw := args[ti]? | throwError "partial application of `{n}` is not supported"
    let ρ ← whnfR ρRaw
    let kind ← if ρ.isConstOf ``String || ρ.isConstOf ``String.Slice then pure "S"
      else if ρ.isConstOf ``Char then pure "C"
      else if ρ matches .forallE _ (.const ``Char _) (.const ``Bool _) _ then pure "P"
      else throwError "`{n}` is supported with a `String`, `Char` or `Char → Bool` pattern (not `{← ppExpr ρ}`)"
    unless pos.all (· < args.size) do throwError "partial application of `{n}` is not supported"
    let (pre, vs) ← lowerValueArgs (pos.toArray.map (args[·]!))
    if let (some s, some pat) := (vs.head?, vs.getLast?) then
      let q := if vs.length == 3 then vs[1]! else .lit (.nat 0)
      let pred ← if kind == "C" then do
          let x ← fresh `c
          pure (Leanto.IR.Expr.lambda [(x, .char)] .bool [.return_ (.prim "char_eq" [.var x, pat])])
        else pure pat
      let size := Leanto.IR.Expr.prim "string_utf8_size" [s]
      let fwd := if kind == "S" then Leanto.IR.Expr.prim "string_find_str" [s, pat, q]
        else .prim "string_find" [s, pred, q]
      match op with
      | "stringFind?" => return some (pre, fwd)
      | "stringFind" | "posFind" => return some (pre, .prim "option_get_d" [fwd, size])
      | "stringRevFind?" | "posRevFind?" =>
        if kind == "S" then throwError "`{n}` with a `{← ppExpr ρ}` pattern is not supported"
        return some (pre, .prim "string_rev_find" [s, pred, if vs.length == 3 then q else size])
      | _ => pure ()
    let impl := Name.mkStr `Leanto.Impl s!"{op}{kind}"
    unless (← getEnv).contains impl do
      throwError "`{n}` with a `{← ppExpr ρ}` pattern is not supported"
    queueFn impl (some (← read).self)
    return some (pre, .call impl vs)
  if ← splitIterOp? n args then
    let some it := args[3]? | throwError "partial application of `{n}` is not supported"
    let (pre, x) ← lowerVal it
    return some (pre, if n == ``Std.Iter.toList then x else .prim "array_to_list" [x])
  return none

/-- Try to optimize `Nat.beq`/`Nat.decEq`/`instDecidableEqNat` on enum `ctorIdx`s
into `enum_eq`. -/
partial def tryEnumEq? (args : Array Expr) : FnM (Option (List Stmt × Leanto.IR.Expr)) := do
  if args.size != 2 then return none
  let env ← getEnv
  let a0 ← normHead args[0]!
  let a1 ← normHead args[1]!
  let handle (tn : Name) (xE : Expr) (other : Expr) : FnM (Option (List Stmt × Leanto.IR.Expr)) := do
    unless isEnumLike env tn do return none
    let info ← ensureType tn
    if let some (tn', yE) := ctorIdxExpr? env other then
      if tn' != tn then return none
      let (p1, x) ← lowerVal xE
      let (p2, y) ← lowerVal yE
      return some (p1 ++ p2, .prim "enum_eq" [x, y])
    if let some k := other.nat? then
      let some (cname, _) := info.ctors[k]? | return none
      let (p1, x) ← lowerVal xE
      return some (p1, .prim "enum_eq" [x, .construct tn (sanitizeField cname) []])
    return none
  if let some (tn, xE) := ctorIdxExpr? env a0 then
    return ← handle tn xE a1
  if let some (tn, yE) := ctorIdxExpr? env a1 then
    return ← handle tn yE a0
  return none

partial def lowerVal (e : Expr) : FnM (List Stmt × Leanto.IR.Expr) := do
  let e ← normHead e
  -- Check if `e` is a builtin `BEq` dictionary coming from a `Std.*Package` order package
  if ofOrderPackage e then
    if let some (elemTyExpr, op) ← nativeBEq? (← inferType e) then
      let _ ← ensureType ``BEq
      let et ← ty elemTyExpr
      let aNm ← fresh `a
      let bNm ← fresh `b
      let lam := Leanto.IR.Expr.lambda [(aNm, et), (bNm, et)] .bool [.return_ (.prim op [.var aNm, .var bNm])]
      return ([], .construct ``BEq "mk" [("beq", lam)])
  match e with
  | .fvar id =>
    match (← get).names[id]? with
    | some nm => return ([], .var nm)
    | none => throwError "unbound fvar `{← ppExpr e}`"
  | .lit (.natVal n) => return ([], .lit (.nat n))
  | .lit (.strVal s) => return ([], .lit (.str s))
  | .proj s idx st =>
    if s == ``String.Slice then throwError slicePositionsError
    let (pre, stE) ← lowerVal st
    if s == ``Prod || s == ``MProd || s == ``PProd then
      return (pre, .prim (if idx == 0 then "prod_fst" else "prod_snd") [stE])
    if s == ``Subtype || s == ``Fin || s == ``Array || s == ``Vector ||
       s == ``String.Pos || s == ``String.Slice.Pos || s == ``String.Pos.Raw ||
       s == ``Std.HashMap || s == ``Std.HashSet || s == ``Decidable then
      return (pre, stE)
    if s == ``Char then
      return (pre, .prim "char_val" [stE])
    if s == ``Leanto.Nat53 then
      return (pre, .prim "n53_to_nat" [stE])
    if s == ``Leanto.Int53 then
      return (pre, .prim "i53_to_int" [stE])
    if s == ``Std.DHashMap.Raw && idx == 0 then
      return (pre, .prim "map_size" [stE])
    let info ← ensureType s
    let some (_, flds) := info.ctors.head? | throwError "bad proj on `{s}`"
    let some (some fn) := flds[idx]? | throwError "erased proj {idx} on `{s}`"
    return (pre, .field stE fn)
  | .lam .. =>
    lambdaTelescope e fun xs body => do
      let mut ps : List (String × Ty) := []
      for x in xs do
        let ld ← x.fvarId!.getDecl
        if ← isErasedType ld.type then continue
        let t ← ty ld.type
        let nm ← bindVar x.fvarId! ld.userName t
        ps := ps ++ [(nm, t)]
      let rt ← tyOfExpr body
      let b ← withReader (fun c => { c with inLambda := true }) (lowerTo body .ret)
      return ([], .lambda ps rt b)
  | _ =>
    if let some res ← tryLowerPureApp e then return res
    let t ← tyOfExpr e
    let tmp ← fresh `_t (isTemp := true)
    let stmts ← lowerTo e (.assign tmp [])
    return (.declare tmp t :: stmts, .var tmp)

partial def tryLowerPureApp (e : Expr) : FnM (Option (List Stmt × Leanto.IR.Expr)) := do
  -- `OfNat.ofNat` literals for Nat, Int, UInt8/16/32/64, USize, Fin, Nat53, Int53
  if e.isAppOf ``OfNat.ofNat && e.getAppNumArgs >= 2 then
    let as := e.getAppArgs
    let tyArg ← whnfR as[0]!
    let t ← ty tyArg
    if let some n := (← normHead as[1]!).nat? then
      match t with
      | .nat =>
        if tyArg.isAppOfArity ``Fin 1 then
          if let some m := (← normHead tyArg.appArg!).nat? then
            if m > 0 then return some ([], .lit (.nat (n % m)))
        else
          return some ([], .lit (.nat n))
      | .int => return some ([], .prim "int_of_nat" [.lit (.nat n)])
      | .uint b => return some ([], .lit (.nat (n % (1 <<< b))))
      | .bounded false => return some ([], .prim "n53_of_nat" [.lit (.nat n)])
      | .bounded true => return some ([], .prim "i53_of_nat" [.lit (.nat n)])
      | _ => pure ()
    -- Fallback: unfold `OfNat.ofNat` if concrete (e.g. `Fin m` with dynamic `m`, user `OfNat`)
    if let some instArg := as[2]? then
      if !instArg.consumeMData.isFVar then
        if let some v ← unfoldDefinition? e then
          let v' := v.headBeta
          if v' != e then return some (← lowerVal v')
  let fn := e.getAppFn
  let args := e.getAppArgs
  -- Local function application (fvar or arbitrary non-const head like a dictionary field projection)
  if fn.isFVar then
    let (preF, fv) ← lowerVal fn
    let (preA, vs) ← lowerValueArgs args
    let fnTy ← match (← get).tys[fn.fvarId!]? with
      | some t => pure t
      | none => tyOfExpr fn
    let res ← applyIrFn fv fnTy vs
    return some (preF ++ preA, res)
  if fn.isProj then
    let (preF, fv) ← lowerVal fn
    let (preA, vs) ← lowerValueArgs args
    let fnTy ← tyOfExpr fn
    let res ← applyIrFn fv fnTy vs
    return some (preF ++ preA, res)
  let some c := fn.constName? | return none
  let lvls := fn.constLevels!
  if c == ``sorryAx then
    throwError "`sorry` (`sorryAx`) is not allowed in exported code or its dependencies"
  if c == ``ite || c == ``dite || c == ``cond || c == ``Bind.bind || c == ``ForIn.forIn ||
     c == ``ForIn'.forIn' || c == ``False.elim || c == ``False.rec || c == ``Empty.elim ||
     c == ``absurd || c.getString!.endsWith "noConfusion" then
    return none
  if (← matchMatcherApp? e).isSome then return none
  if c.getString!.startsWith "_sparseCasesOn" || c.getString!.startsWith "match_" then return none
  let env ← getEnv
  if Lean.isCasesOnRecursor env c || isRecursor env c then return none
  -- Monad `pure` / `throw`
  if c == ``Pure.pure && args.size == 4 then
    match ← detectMonad args[0]! with
    | some .id => return some (← lowerVal args[3]!)
    | some (.except _) =>
      let (pre, v) ← lowerVal args[3]!
      return some (pre, .prim "except_ok" [v])
    | none => return none
  if (c == ``MonadExcept.throw || c == ``MonadExceptOf.throw) && args.size >= 5 then
    let (pre, v) ← lowerVal args.back!
    return some (pre, .prim "except_error" [v])
  -- Builtin `Max.max` / `Min.min` on `Nat`, `Nat53`, `Int53`
  if let some op ← builtinMinMax? env c args then
    let skipInst (_ : Nat) (_ : Expr) (bi : BinderInfo) : Bool := bi.isInstImplicit
    return some (← applyConst c lvls args (.prim op) (skipParam := skipInst))
  -- Polymorphic or concrete class projection applied to a dictionary (e.g. `BEq.beq inst a b`, `Inhabited.default inst`)
  if let some pinfo := env.getProjectionFnInfo? c then
    if pinfo.fromClass && args.size >= pinfo.numParams + 1 then
      let instArg := args[pinfo.numParams]!
      let (preI, instE) ← lowerVal instArg
      let clsName := pinfo.ctorName.getPrefix
      let info ← ensureType clsName
      let some (_, flds) := info.ctors.head? | throwError "bad class proj `{c}`"
      let some (some fname) := flds[pinfo.i]? | throwError "erased class field `{c}`"
      let fieldExpr := Leanto.IR.Expr.field instE fname
      let extraArgs := args.extract (pinfo.numParams + 1) args.size
      if extraArgs.isEmpty then
        return some (preI, fieldExpr)
      let fieldTy ← tyOfExpr (mkAppN fn (args.take (pinfo.numParams + 1)))
      let (preA, vs) ← lowerValueArgs extraArgs
      let res ← applyIrFn fieldExpr fieldTy vs
      return some (preI ++ preA, res)
  -- Builtin `BEq` instance as a dictionary value (avoids lowering `Std.*Package` or `instBEqOfDecidableEq`)
  if let some (elemTyExpr, op) ← nativeBEq? (← inferType e) then
    if !isUserModule env c && c != ``BEq.mk then
      let _ ← ensureType ``BEq
      let et ← ty elemTyExpr
      let aNm ← fresh `a
      let bNm ← fresh `b
      let lam := Leanto.IR.Expr.lambda [(aNm, et), (bNm, et)] .bool [.return_ (.prim op [.var aNm, .var bNm])]
      return some ([], .construct ``BEq "mk" [("beq", lam)])
  -- `panic!`, `panicCore`, `panicWithPosWithDecl`
  if c == ``panicWithPosWithDecl && args.size >= 7 then
    let α := args[0]!
    let inst := args[1]!
    let modStr := match (← normHead args[2]!) with | .lit (.strVal s) => s | _ => ""
    let declStr := match (← normHead args[3]!) with | .lit (.strVal s) => s | _ => ""
    let lineNum := (← normHead args[4]!).nat?.getD 0
    let colNum := (← normHead args[5]!).nat?.getD 0
    let prefix_ := s!"PANIC at {declStr} {modStr}:{lineNum}:{colNum}: "
    let (preM, msgE) ← match ← normHead args[6]! with
      | .lit (.strVal s) => pure ([], Leanto.IR.Expr.lit (.str (prefix_ ++ s)))
      | mExpr => do
        let (pm, mv) ← lowerVal mExpr
        pure (pm, .prim "string_append" [.lit (.str prefix_), mv])
    let (preD, defE) ← lowerDefaultVal α inst
    let extraArgs := args.extract 7 args.size
    if extraArgs.isEmpty then
      return some (preM ++ preD, .prim "panic" [msgE, defE])
    let baseTy ← ty α
    let (preE, evs) ← lowerValueArgs extraArgs
    let res ← applyIrFn (.prim "panic" [msgE, defE]) baseTy evs
    return some (preM ++ preD ++ preE, res)
  if (c == ``panic || c == ``panicCore) && args.size >= 3 then
    let α := args[0]!
    let inst := args[1]!
    let (preM, msgE) ← lowerVal args[2]!
    let (preD, defE) ← lowerDefaultVal α inst
    let extraArgs := args.extract 3 args.size
    if extraArgs.isEmpty then
      return some (preM ++ preD, .prim "panic" [msgE, defE])
    let baseTy ← ty α
    let (preE, evs) ← lowerValueArgs extraArgs
    let res ← applyIrFn (.prim "panic" [msgE, defE]) baseTy evs
    return some (preM ++ preD ++ preE, res)
  -- String positions, searches, slices, patterns
  if let some r ← lowerPosConst? c lvls args then return some r
  if let some impl := stringPlainFn? c then
    match impl with
    | none => return some (← applyConst c lvls args fun | [x] => x | vs => vs.head!)
    | some f =>
      queueFn f (some (← read).self)
      return some (← applyConst c lvls args (.call f))
  if let some (op, si, pi, ri) := stringPatternFn? c then
    let some ρRaw := args[0]? | throwError "partial application of `{c}` is not supported"
    let ρ ← whnfR ρRaw
    let kind ← if ρ.isConstOf ``String || ρ.isConstOf ``String.Slice then pure "S"
      else if ρ.isConstOf ``Char then pure "C"
      else if ρ matches .forallE _ (.const ``Char _) (.const ``Bool _) _ then pure "P"
      else throwError "`{c}` is supported with a `String`, `Char` or `Char → Bool` pattern (not `{← ppExpr ρ}`)"
    if op == "Replace" then
      let some αRaw := args[4]? | throwError "partial application of `{c}` is not supported"
      let α ← whnfR αRaw
      unless α.isConstOf ``String || α.isConstOf ``String.Slice do
        throwError "`{c}` is supported with a `String` replacement (not `{← ppExpr α}`)"
    let impl := match op, kind with
      | "StartsWith", "S" => ``Leanto.Impl.stringStartsWith
      | "StartsWith", "C" => ``Leanto.Impl.stringStartsWithChar
      | "EndsWith", "S" => ``Leanto.Impl.stringEndsWith
      | "EndsWith", "C" => ``Leanto.Impl.stringEndsWithChar
      | _, _ => Name.mkStr `Leanto.Impl s!"string{op}{kind}"
    let pos := [si, pi] ++ ri.toList
    unless pos.all (· < args.size) do throwError "partial application of `{c}` is not supported"
    let (pre, vs) ← lowerValueArgs (pos.toArray.map (args[·]!))
    if kind == "S" && (op == "Contains" || op == "Replace") then
      return some (pre, .prim (if op == "Contains" then "string_contains" else "string_replace") vs)
    queueFn impl (some (← read).self)
    return some (pre, .call impl vs)
  -- `enum_eq` optimization on enum-like inductives
  if c == ``instDecidableEqNat || c == ``Nat.decEq || c == ``Nat.beq then
    if let some r ← tryEnumEq? args then return some r
  if let some (.const tn _) := (env.find? c).bind (decEqOf? ·.type) then
    if isEnumLike env tn && args.size == 2 then
      let (p1, a) ← lowerVal args[0]!
      let (p2, b) ← lowerVal args[1]!
      return some (p1 ++ p2, .prim "enum_eq" [a, b])
  if c == ``getObjTagNat then
    if let some (tn, a) := ctorIdxExpr? env e then
      let f := tn.str "ctorIdx"
      queueFn f (some (← read).self)
      let (pre, v) ← lowerVal a
      return some (pre, .call f [v])
  -- Core builtin constructors & special library redirects
  match c with
  | ``Bool.true => return some ([], .lit (.bool true))
  | ``Bool.false => return some ([], .lit (.bool false))
  | ``Unit.unit | ``PUnit.unit => return some ([], .lit .unit)
  | ``Nat.zero => return some ([], .lit (.nat 0))
  | ``Nat.succ => return some (← applyConst c lvls args fun vs => .prim "nat_add" (vs ++ [.lit (.nat 1)]))
  | ``List.nil => return some (← applyConst c lvls args (.prim "list_nil"))
  | ``List.cons => return some (← applyConst c lvls args (.prim "list_cons"))
  | ``Option.none => return some (← applyConst c lvls args (.prim "option_none"))
  | ``Option.some =>
    let op ← match args[0]? with
      | some a => pure (if ← nullableArg a then "option_some_boxed" else "option_some")
      | none => pure "option_some"
    return some (← applyConst c lvls args (.prim op))
  | ``Except.ok => return some (← applyConst c lvls args (.prim "except_ok"))
  | ``Except.error => return some (← applyConst c lvls args (.prim "except_error"))
  | ``Prod.mk | ``MProd.mk => return some (← applyConst c lvls args (.prim "prod_mk"))
  | ``Prod.fst | ``MProd.fst => return some (← applyConst c lvls args (.prim "prod_fst"))
  | ``Prod.snd | ``MProd.snd => return some (← applyConst c lvls args (.prim "prod_snd"))
  | ``Decidable.isTrue | ``instDecidableTrue => return some ([], .lit (.bool true))
  | ``Decidable.isFalse | ``instDecidableFalse => return some ([], .lit (.bool false))
  | ``id =>
    return some (← applyConst c lvls args fun | [v] => v | vs => vs.headD (.lit .unit))
  | ``Array.empty | ``Array.mkEmpty | ``Array.emptyWithCapacity =>
    return some ([], .prim "array_empty" [])
  | ``Char.ofNat | ``Char.ofNatAux =>
    if let some a := args[0]? then
      if let some n := (← normHead a).nat? then
        return some ([], .lit (.char (Char.ofNat n)))
    return some (← applyConst c lvls args (.prim "char_of_nat"))
  | ``Char.mk =>
    if let some a := args[0]? then
      if let some n := (← normHead a).nat? then
        return some ([], .lit (.char (Char.ofNat n)))
    return some (← applyConst c lvls args fun vs => .prim "char_of_nat" [.prim "uint32_to_nat" vs])
  | ``String.decLE =>
    return some (← applyConst c lvls args fun vs => .prim "bool_not" [.prim "string_lt" vs.reverse])
  | ``String.isEmpty | ``String.Slice.isEmpty =>
    return some (← applyConst c lvls args fun vs => .prim "string_eq" (vs ++ [.lit (.str "")]))
  | ``String.compare =>
    queueFn ``Leanto.Impl.stringCompare (some (← read).self)
    return some (← applyConst ``Leanto.Impl.stringCompare [] args (.call ``Leanto.Impl.stringCompare))
  | ``String.isPrefixOf =>
    queueFn ``Leanto.Impl.stringStartsWith (some (← read).self)
    return some (← applyConst c lvls args fun
      | [p, s] => .call ``Leanto.Impl.stringStartsWith [s, p]
      | vs => .call ``Leanto.Impl.stringStartsWith vs.reverse)
  | ``String.isNat | ``String.toNat? | ``String.isInt | ``String.toInt? =>
    let impl := match c with
      | ``String.isNat => ``Leanto.Impl.stringIsNat
      | ``String.toNat? => ``Leanto.Impl.stringToNat?
      | ``String.isInt => ``Leanto.Impl.stringIsInt
      | _ => ``Leanto.Impl.stringToInt?
    queueFn impl (some (← read).self)
    return some (← applyConst impl [] args (.call impl))
  | ``Array.findSome? | ``Array.findRev? | ``Array.findSomeRev? =>
    let impl := match c with
      | ``Array.findSome? => ``Leanto.Impl.arrayFindSome?
      | ``Array.findRev? => ``Leanto.Impl.arrayFindRev?
      | _ => ``Leanto.Impl.arrayFindSomeRev?
    let target := (← instCall? impl args).getD impl
    queueFn target (some (← read).self)
    return some (← applyConst impl lvls args (.call target))
  | ``List.get?Internal =>
    let impl := ``Leanto.Impl.listGet?
    let target := (← instCall? impl args).getD impl
    queueFn target (some (← read).self)
    return some (← applyConst impl lvls args (.call target))
  | ``Std.HashMap.emptyWithCapacity | ``Std.DHashMap.Raw.mk =>
    return some ([], .prim "map_empty" [])
  | ``Std.HashMap.mk | ``Std.HashSet.mk =>
    let i := if c == ``Std.HashMap.mk then 4 else 3
    let some mExpr := args[i]? | throwError "partial application of `{c}` is not supported"
    return some (← lowerVal mExpr)
  | _ => pure ()
  -- `!` accessors (`List.get!Internal`, `Array.get!Internal`, `Array.eraseIdx!`, `Array.set!`)
  if let some (_, op, isArray) := bangOps.find? (·.1 == c) then
    let msg ← bangMessage c
    let (pre, res) ← applyConst c lvls args fun vs =>
      let (xs, i) := match op, vs with
        | "list_get_bang", [_, xs, i] | _, xs :: i :: _ => (xs, i)
        | _, _ => (.lit .unit, .lit .unit)
      let size := Leanto.IR.Expr.prim (if isArray then "array_size" else "list_length") [xs]
      .prim "panic_unless" [.prim "nat_lt" [i, size], .lit (.str msg), .prim op vs]
    return some (pre, res)
  -- Order-blind sinks (`HashSet.ofList`, `List.length`, `List.any`, `List.all`, `List.contains`, `List.elem`, `List.isEmpty`)
  if let some sinkPos := orderBlindSinks.lookup c then
    if let some (_, op, _) := setPrims.find? (·.1 == c) then
      if let some k := args[0]? then
        let k ← whnfR k
        unless isValueKey env k do
          throwError "`{c}` on elements of type `{← ppExpr k}` is not supported yet: generated sets compare elements by value"
      -- Lower the collection arg in order-free mode
      if let some collArg := args[sinkPos]? then
        let collNorm ← normHead collArg
        let collHead := collNorm.getAppFn.constName?
        if collHead.any fun h => (iterOps.lookup h).isSome || (orderBlindMaps.lookup h).isSome then
          let (pColl, vColl) ← lowerOrderFreeVal collArg
          let isArr := c == ``Std.HashSet.ofArray
          let vColl := if isArr then .prim "array_to_list" [vColl] else vColl
          if c == ``Std.HashSet.ofList then
            return some (pColl, .prim op [vColl])
          else if c == ``Std.HashSet.insertMany then
            if let some setArg := args[5]? then
              let (pSet, vSet) ← lowerVal setArg
              return some (pSet ++ pColl, .prim op [vSet, vColl])
    else if let some op ← typedPrimOf? env c args then
      let op' ← boxedOp c args op
      let skipInst (_ : Nat) (d : Expr) (bi : BinderInfo) : Bool :=
        bi.isInstImplicit || d.isAppOf ``BEq || d.isAppOf ``Hashable || d.isAppOf ``Add || d.isAppOf ``Zero
      return some (← applyConst c lvls args (.prim op') (skipParam := skipInst) (orderFreePos? := some sinkPos))
    else if let some op := primLookup? c then
      let op' ← boxedOp c args op
      return some (← applyConst c lvls args (.prim op') (orderFreePos? := some sinkPos))
  -- Typed primitives (`List.sum`, `List.contains`, `List.elem`, `Array.contains`, `Std.HashMap.*`)
  if let some op ← typedPrimOf? env c args then
    return some (← lowerTablePrim c lvls args (← boxedOp c args op))
  -- `UInt<a>.toUInt<b>` width conversions
  if let some (a, b) := uintConv? c then
    return some (← applyConst c lvls args fun vs => .prim s!"uint{b}_of_nat" [.prim s!"uint{a}_to_nat" vs])
  -- Standard primitives (with `_boxed` marks and partial application via `applyConst`)
  if let some op := primLookup? c then
    let op' ← boxedOp c args op
    return some (← applyConst c lvls args (.prim op'))
  -- `Std.HashSet` primitives and rejections
  if let some (_, op, withUnit) := setPrims.find? (·.1 == c) then
    if let some k := args[0]? then
      let k ← whnfR k
      unless isValueKey env k do
        throwError "`{c}` on elements of type `{← ppExpr k}` is not supported yet: generated sets compare elements by value, so they must be `Nat`, `Int`, `String`, `Char`, `Bool`, `UIntN`, or pairs, structures and enums of those"
    if op == "map_empty" then return some ([], .prim op [])
    return some (← lowerTablePrim c lvls args op withUnit)
  if (`Std.HashSet).isPrefixOf c then
    if setOrdered.contains c then
      throwError "`{c}` is not supported: its result depends on the order of the set's elements, which comes from Lean's hash table layout. Keep a list of the elements alongside the set instead, or only use the list in ways that ignore its order (`HashSet.ofList (s.toList.map f)`, `length`, `any`, `all`, `contains`)"
    throwError "`{c}` has no native mapping yet; supported on `Std.HashSet`: `insert`, `contains`/`∈`, `erase`, `size`, `isEmpty`, `emptyWithCapacity`/`\{}`, `∪`, `∩`, `\\`, `filter`, `all`, `any`, `==`, `ofList`, `ofArray`, `insertMany`"
  -- `Std.HashMap` rejections
  if (`Std.HashMap).isPrefixOf c || (`Std.DHashMap).isPrefixOf c then
    if let some k := args[0]? then
      let k ← whnfR k
      unless isValueKey env k do
        throwError "`{c}` on keys of type `{← ppExpr k}` is not supported yet: generated maps compare keys by value, so keys must be `Nat`, `Int`, `String`, `Char`, `Bool`, `UIntN`, or pairs, structures and enums of those"
    if mapOrdered.contains c then
      throwError "`{c}` is not supported: its result depends on the order of the map's entries, which comes from Lean's hash table layout. Iterate over a list of the keys instead (e.g. `peers.map (m.getD · d)`), or only use the list in ways that ignore its order (`HashSet.ofList (m.keys.map f)`, `length`, `any`, `all`, `contains`)"
    throwError "`{c}` has no native mapping yet; supported on `Std.HashMap`: `insert`, `get?`/`m[k]?`, `getD`, `contains`/`∈`, `erase`, `size`, `isEmpty`, `insertIfNew`, `alter` and `modify` (outside `do` blocks), `∪`, `∩`, `\\`, `filter`, `all`, `any`, `ofList`, `ofArray`, `insertMany`"
  if Lean.isExtern env c then
    throwError "`{c}` is implemented natively in Lean (`@[extern]`) and has no leanto primitive yet"
  match env.find? c with
  | some (.ctorInfo cv) =>
    let info ← ensureType cv.induct
    let some (_, flds) := info.ctors.find? (·.1 == c) | throwError "missing ctor info `{c}`"
    let rawCtor := sanitizeField c
    -- Determine target type name (supports `namedTy` `_boxed` type copies when present)
    let mut tn := cv.induct
    if cv.numParams > 0 && args.size >= cv.numParams + cv.numFields then
      try
        if let .named m _ ← tyOfExpr e then tn := m
      catch _ => pure ()
    let suppliedFields := args.size - min args.size cv.numParams
    if suppliedFields < cv.numFields then
      -- Partially applied constructor: eta-expand via `applyConst`
      let fnames := flds.filterMap id
      return some (← applyConst c lvls args fun vs =>
        .construct tn rawCtor (fnames.zip vs))
    let mut pre : List Stmt := []
    let mut fieldExprs : List (String × Leanto.IR.Expr) := []
    for (mf, i) in flds.zipIdx do
      if let some fname := mf then
        if let some a := args[cv.numParams + i]? then
          let (p, v) ← lowerVal a
          pre := pre ++ p
          fieldExprs := fieldExprs ++ [(fname, v)]
    return some (pre, .construct tn rawCtor fieldExprs)
  | some (.defnInfo _) | some (.opaqueInfo _) =>
    -- Plain structure field projection (non-class)
    if let some pinfo := env.getProjectionFnInfo? c then
      if !pinfo.fromClass && args.size >= pinfo.numParams + 1 then
        let sName := pinfo.ctorName.getPrefix
        if sName == ``String.Slice then throwError slicePositionsError
        let (pre, stE) ← lowerVal args[pinfo.numParams]!
        let fieldExpr ← do
          if sName == ``Prod || sName == ``MProd || sName == ``PProd then
            pure (Leanto.IR.Expr.prim (if pinfo.i == 0 then "prod_fst" else "prod_snd") [stE])
          else if sName == ``Subtype || sName == ``Fin || sName == ``Array || sName == ``Vector ||
                  sName == ``String.Pos || sName == ``String.Slice.Pos || sName == ``String.Pos.Raw ||
                  sName == ``Std.HashMap || sName == ``Std.HashSet || sName == ``Decidable then
            pure stE
          else if sName == ``Char then
            pure (.prim "char_val" [stE])
          else if sName == ``Leanto.Nat53 then
            pure (.prim "n53_to_nat" [stE])
          else if sName == ``Leanto.Int53 then
            pure (.prim "i53_to_int" [stE])
          else
            let info ← ensureType sName
            let some (_, flds) := info.ctors.head? | throwError "bad struct proj `{c}`"
            let some (some fnm) := flds[pinfo.i]? | throwError "erased field `{c}`"
            pure (.field stE fnm)
        let extraArgs := args.extract (pinfo.numParams + 1) args.size
        if extraArgs.isEmpty then
          return some (pre, fieldExpr)
        let fieldTy ← tyOfExpr (mkAppN fn (args.take (pinfo.numParams + 1)))
        let (preA, vs) ← lowerValueArgs extraArgs
        let res ← applyIrFn fieldExpr fieldTy vs
        return some (pre ++ preA, res)
    let target := (← instCall? c args).getD c
    queueFn target (some (← read).self)
    return some (← applyConst c lvls args (.call target))
  | some (.inductInfo _) => throwError "types as values are not supported: `{c}`"
  | _ => return none

/-- Lower the `default` value of an `Inhabited α` instance `inst` (for `panic!`). -/
partial def lowerDefaultVal (α inst : Expr) : FnM (List Stmt × Leanto.IR.Expr) := do
  let inst' ← normHead inst
  if inst'.isFVar then
    let (pre, instE) ← lowerVal inst'
    return (pre, .field instE "default")
  -- Try reducing `Inhabited.default α inst`
  let defExpr := mkApp2 (.const ``Inhabited.default [Level.zero]) α inst'
  let reduced ← reduceClassApp defExpr
  if reduced != defExpr && !reduced.isAppOf ``Inhabited.default then
    return ← lowerVal reduced
  let (pre, instE) ← lowerVal inst'
  return (pre, .field instE "default")

partial def lowerValueArgs (args : Array Expr) : FnM (List Stmt × List Leanto.IR.Expr) := do
  let mut pre : List Stmt := []
  let mut vs : List Leanto.IR.Expr := []
  for a in args do
    if ← isErasedArg a then continue
    let (p, v) ← lowerVal a
    pre := pre ++ p
    vs := vs ++ [v]
  return (pre, vs)

/-- Check if `e` is a self-tail-call of `ctx.self` (accounting for `_boxed` instances). -/
partial def selfTailCall? (e : Expr) : FnM (Option (List Stmt × List Leanto.IR.Expr)) := do
  let ctx ← read
  if ctx.inLambda || ctx.noLoop then return none
  let some c := e.getAppFn.constName? | return none
  let args := e.getAppArgs
  let target ← match (← getThe State).insts.find? ctx.self with
    | some (base, _) =>
      if c == base then pure ((← instCall? c args).getD c) else pure c
    | none => pure c
  if target != ctx.self then return none
  let (pre, vs) ← lowerValueArgs args
  if vs.length == ctx.selfParams.length then return some (pre, vs)
  return none

partial def lowerTo (e : Expr) (dest : Dest) : FnM (List Stmt) := do
  let e ← normHead e
  if dest matches .ret then
    if let some (pre, vs) ← selfTailCall? e then
      let ctx ← read
      modify fun s => { s with loops := true }
      let targets := (ctx.selfParams.zip vs).filter fun (p, v) =>
        match v with | .var x => x != p | _ => true
      return pre ++ [.assign targets, .continue_]
  if let .letE nm t v body _ := e then
    if ← isErasedType t then
      return ← lowerTo (body.instantiate1 v) dest
    let irT ← ty t
    let (pre, vE) ← lowerVal v
    return ← withLocalDeclD nm t fun x => do
      let vnm ← bindVar x.fvarId! nm irT (isTemp := isTempBinder nm)
      -- Keep typed `let` for `map_empty` so backends know the map's key/value types
      if vE matches .prim "map_empty" _ then
        modify fun s => { s with temps := s.temps.erase vnm }
      let kStmts ← lowerTo (body.instantiate1 x) dest
      return pre ++ (.let_ vnm irT vE :: kStmts)
  if let .app (.lam nm t body _) v := e then
    if ← isErasedType t then
      return ← lowerTo (body.instantiate1 v) dest
    let irT ← ty t
    let (pre, vE) ← lowerVal v
    return ← withLocalDeclD nm t fun x => do
      let vnm ← bindVar x.fvarId! nm irT (isTemp := isTempBinder nm)
      if vE matches .prim "map_empty" _ then
        modify fun s => { s with temps := s.temps.erase vnm }
      let kStmts ← lowerTo (body.instantiate1 x) dest
      return pre ++ (.let_ vnm irT vE :: kStmts)
  if e.getAppFn.isLambda && e.getAppNumArgs > 0 then
    return ← lowerTo e.headBeta dest
  if let some unfolded ← unfoldMatcher? e then
    return ← lowerTo unfolded dest
  let fn := e.getAppFn
  let args := e.getAppArgs
  if let some c := fn.constName? then
    if c == ``False.elim || c == ``False.rec || c == ``Empty.elim || c == ``absurd ||
       c.getString!.endsWith "noConfusion" then
      return [.unreachable_]
    if c == ``ite && args.size == 5 then
      let (pre, cond) ← lowerVal args[2]!
      let tS ← lowerTo args[3]! dest
      let fS ← lowerTo args[4]! dest
      return pre ++ [.if_ cond tS fS]
    if c == ``dite && args.size == 5 then
      let (pre, cond) ← lowerVal args[2]!
      let lowerDiteBranch (branch : Expr) (prop : Expr) : FnM (List Stmt) := do
        match branch.consumeMData with
        | .lam nm t b _ =>
          withLocalDeclD nm t fun x => lowerTo (b.instantiate1 x) dest
        | _ =>
          withLocalDeclD `h prop fun x => lowerTo (mkApp branch x).headBeta dest
      let tBody ← lowerDiteBranch args[3]! args[1]!
      let fBody ← lowerDiteBranch args[4]! (mkApp (.const ``Not []) args[1]!)
      return pre ++ [.if_ cond tBody fBody]
    if c == ``cond && args.size == 4 then
      let (pre, cond) ← lowerVal args[1]!
      let tS ← lowerTo args[2]! dest
      let fS ← lowerTo args[3]! dest
      return pre ++ [.if_ cond tS fS]
    let hooks : DoHooks := { normHead := normHead, unfoldMatcher? := unfoldMatcher?, lowerVal := lowerVal, lowerTo := lowerTo }
    if c == ``Bind.bind && args.size == 6 then
      if let some dm ← detectMonad args[0]! then
        return ← lowerBind hooks dm args[2]! args[4]! args[5]! dest
    if c == ``ForIn.forIn && args.size == 8 then
      if let some dm ← detectMonad args[0]! then
        return ← lowerForInDispatch hooks dm args[1]! args[2]! args[4]! args[5]! args[6]! args[7]! (hasProof := false) dest
    if c == ``ForIn'.forIn' && args.size == 9 then
      if let some dm ← detectMonad args[0]! then
        return ← lowerForInDispatch hooks dm args[1]! args[2]! args[5]! args[6]! args[7]! args[8]! (hasProof := true) dest
    let env ← getEnv
    if Lean.isCasesOnRecursor env c || isRecursor env c then
      return ← lowerCasesOn c args dest
  match e with
  | .fvar _ | .lit _ | .proj .. | .lam .. =>
    let (pre, v) ← lowerVal e
    return pre ++ deliver dest v
  | _ =>
    if let some (pre, v) ← tryLowerPureApp e then
      return pre ++ deliver dest v
    throwError "unsupported expression: `{← ppExpr e}`"

/-- Dispatch `ForIn.forIn` and `ForIn'.forIn'` over `List`/`Array` (delegating to `Do.lowerForIn`
with a fallback supporting `casesOn` inside loop steps) and over `Std.Legacy.Range`/`Std.Range`. -/
partial def lowerForInDispatch (hooks : DoHooks) (dm : DoMonad) (collTyExpr elemTyExpr stTyExpr xsExpr initExpr bodyExpr : Expr)
    (hasProof : Bool) (dest : Dest) : FnM (List Stmt) := do
  let collTy ← whnfR collTyExpr
  let isRange := collTy.isConstOf ``Std.Legacy.Range || collTy.isConstOf `Std.Range
  -- Strip the membership proof binder for `ForIn'`
  let bodyExpr ← if hasProof then
      match bodyExpr.consumeMData with
      | .lam n1 t1 (.lam _ _ b _) bi1 =>
        pure (.lam n1 t1 (b.instantiate1 (.const ``Unit.unit [])) bi1)
      | other => pure other
    else pure bodyExpr
  if !isRange then
    -- Try `Do.lowerForIn` first; fall back to our extended step lowerer if the body contains `casesOn`.
    let savedFn ← get
    let savedSt ← getThe State
    try
      return ← lowerForIn hooks dm elemTyExpr stTyExpr xsExpr initExpr bodyExpr dest
    catch _ =>
      set savedFn
      set savedSt
      return ← lowerLoopForIn dm (isRange := false) elemTyExpr stTyExpr xsExpr initExpr bodyExpr dest
  return ← lowerLoopForIn dm (isRange := true) elemTyExpr stTyExpr xsExpr initExpr bodyExpr dest

/-- Extract `(start, stop, step)` expressions from a `Std.Legacy.Range` / `Std.Range` expression. -/
partial def rangeComponents (rExpr : Expr) : FnM (List Stmt × Leanto.IR.Expr × Leanto.IR.Expr × Leanto.IR.Expr) := do
  let r ← normHead rExpr
  let fn := r.getAppFn
  let args := r.getAppArgs
  if fn.isConstOf ``Std.Legacy.Range.mk || fn.isConstOf `Std.Range.mk then
    if args.size >= 3 then
      let (p1, s) ← lowerVal args[0]!
      let (p2, e) ← lowerVal args[1]!
      let (p3, st) ← lowerVal args[2]!
      return (p1 ++ p2 ++ p3, s, e, st)
  -- Fallback: unfold range expression or project fields
  let (p, rv) ← lowerVal r
  return (p, .field rv "start", .field rv "stop", .field rv "step")

/-- Extended `forIn` lowering supporting `Std.Legacy.Range`/`Std.Range` and `casesOn` inside loop steps. -/
partial def lowerLoopForIn (dm : DoMonad) (isRange : Bool) (elemTyExpr stTyExpr xsExpr initExpr bodyExpr : Expr)
    (dest : Dest) : FnM (List Stmt) := do
  let (preInit, initV) ← lowerVal initExpr
  let elemTy ← ty elemTyExpr
  let stTy ← ty stTyExpr
  let (elemNm, stNm, mkStep) : Name × Name × (Expr → Expr → Expr) := match bodyExpr.consumeMData with
    | .lam n1 _ (.lam n2 _ b _) _ => (n1, n2, fun e s => (b.instantiate1 s).instantiate1 e)
    | _ => (`x, `s, fun e s => mkApp2 bodyExpr e s)
  let stVar ← fresh stNm
  withLocalDeclD elemNm elemTyExpr fun elemX =>
    withLocalDeclD stNm stTyExpr fun stX => do
      let elemVar ← bindVar elemX.fvarId! elemNm elemTy
      modify fun s => { s with names := s.names.insert stX.fvarId! stVar, tys := s.tys.insert stX.fvarId! stTy }
      let stepBody := mkStep elemX stX
      let finishLoop (finalExpr : Leanto.IR.Expr) : List Stmt :=
        match dm with
        | .id => deliver dest finalExpr
        | .except _ => deliver dest (.prim "except_ok" [finalExpr])
      let canInline : Bool := match dest with
        | .ret => true
        | .bind _ _ k | .assign _ k | .bindExcept _ _ _ k _ =>
          !k.isEmpty && (k.getLast? matches some (.return_ _) | some (.if_ ..) | some (.match_ ..))
      let buildLoop (onDone onErr : Leanto.IR.Expr → List Stmt) : FnM (List Stmt × List Stmt) := do
        let stepStmts ← lowerLoopStep dm stTy stVar stepBody onDone onErr
        if isRange then
          let (preR, startV, stopV, stepV) ← rangeComponents xsExpr
          let idxVar ← fresh `_i
          let stopVar ← fresh `_stop (isTemp := true)
          let stepVar ← fresh `_step (isTemp := true)
          let stepIsOne := stepV matches .lit (.nat 1)
          let initStmts : List Stmt :=
            [.var_ idxVar .nat startV, .let_ stopVar .nat stopV] ++
            (if stepIsOne then [] else [.let_ stepVar .nat stepV]) ++
            [.var_ stVar stTy initV]
          let adv := if stepIsOne then Leanto.IR.Expr.lit (.nat 1) else .var stepVar
          let loopBody : List Stmt := [
            .if_ (.prim "bool_not" [.prim "nat_lt" [.var idxVar, .var stopVar]]) (onDone (.var stVar)) [],
            .let_ elemVar .nat (.var idxVar),
            .assign [(idxVar, .prim "nat_add" [.var idxVar, adv])]
          ] ++ stepStmts
          return (preR ++ preInit, initStmts ++ [.loop loopBody])
        else
          let (preXs, xsV) ← lowerVal xsExpr
          let idxVar ← fresh `_i
          let xsVar ← fresh `_xs (isTemp := true)
          let initStmts : List Stmt := [
            .let_ xsVar (.array elemTy) xsV,
            .var_ idxVar .index (.prim "index_zero" []),
            .var_ stVar stTy initV
          ]
          let loopBody : List Stmt := [
            .if_ (.prim "list_done" [.var xsVar, .var idxVar]) (onDone (.var stVar)) [],
            .let_ elemVar elemTy (.prim "list_at" [.var xsVar, .var idxVar]),
            .assign [(idxVar, .prim "index_add" [.var idxVar, .lit (.nat 1)])]
          ] ++ stepStmts
          return (preXs ++ preInit, initStmts ++ [.loop loopBody])
      if !canInline then
        let loopFnRet := match dm with | .id => stTy | .except e => .except e stTy
        let (pre, stmts) ← buildLoop
          (fun f => [.return_ (match dm with | .id => f | .except _ => .prim "except_ok" [f])])
          (fun e => [.return_ (.prim "except_error" [e])])
        let lam := Leanto.IR.Expr.lambda [] loopFnRet stmts
        return pre ++ deliver dest (.apply lam [])
      let (pre, stmts) ← buildLoop finishLoop (fun e => deliver dest (.prim "except_error" [e]))
      return pre ++ stmts

partial def lowerLoopStep (dm : DoMonad) (stTy : Ty) (stVar : String) (e : Expr)
    (onDone : Leanto.IR.Expr → List Stmt) (onErr : Leanto.IR.Expr → List Stmt) : FnM (List Stmt) := do
  let e ← normHead e
  if let .letE nm t v body _ := e then
    if ← isErasedType t then
      return ← lowerLoopStep dm stTy stVar (body.instantiate1 v) onDone onErr
    if nm.eraseMacroScopes == `__do_jp then
      return ← lowerLoopStep dm stTy stVar (body.instantiate1 v).headBeta onDone onErr
    let irT ← ty t
    let (pre, vE) ← lowerVal v
    return ← withLocalDeclD nm t fun x => do
      let vnm ← bindVar x.fvarId! nm irT (isTemp := isTempBinder nm)
      let rest ← lowerLoopStep dm stTy stVar (body.instantiate1 x) onDone onErr
      return pre ++ (.let_ vnm irT vE :: rest)
  if let .app (.lam nm t body _) v := e then
    if ← isErasedType t then
      return ← lowerLoopStep dm stTy stVar (body.instantiate1 v) onDone onErr
    if nm.eraseMacroScopes == `__do_jp then
      return ← lowerLoopStep dm stTy stVar (body.instantiate1 v).headBeta onDone onErr
    let irT ← ty t
    let (pre, vE) ← lowerVal v
    return ← withLocalDeclD nm t fun x => do
      let vnm ← bindVar x.fvarId! nm irT (isTemp := isTempBinder nm)
      let rest ← lowerLoopStep dm stTy stVar (body.instantiate1 x) onDone onErr
      return pre ++ (.let_ vnm irT vE :: rest)
  if e.getAppFn.isLambda && e.getAppNumArgs > 0 then
    return ← lowerLoopStep dm stTy stVar e.headBeta onDone onErr
  if let some unfolded ← unfoldMatcher? e then
    return ← lowerLoopStep dm stTy stVar unfolded onDone onErr
  let fn := e.getAppFn
  let args := e.getAppArgs
  if let some c := fn.constName? then
    if c == ``ite && args.size == 5 then
      let (pre, cond) ← lowerVal args[2]!
      let tS ← lowerLoopStep dm stTy stVar args[3]! onDone onErr
      let fS ← lowerLoopStep dm stTy stVar args[4]! onDone onErr
      return pre ++ [.if_ cond tS fS]
    if c == ``dite && args.size == 5 then
      let (pre, cond) ← lowerVal args[2]!
      let lowerDiteBranch (branch : Expr) (prop : Expr) : FnM (List Stmt) := do
        match branch.consumeMData with
        | .lam nm t b _ =>
          withLocalDeclD nm t fun x => lowerLoopStep dm stTy stVar (b.instantiate1 x) onDone onErr
        | _ =>
          withLocalDeclD `h prop fun x => lowerLoopStep dm stTy stVar (mkApp branch x).headBeta onDone onErr
      let tS ← lowerDiteBranch args[3]! args[1]!
      let fS ← lowerDiteBranch args[4]! (mkApp (.const ``Not []) args[1]!)
      return pre ++ [.if_ cond tS fS]
    if c == ``cond && args.size == 4 then
      let (pre, cond) ← lowerVal args[1]!
      let tS ← lowerLoopStep dm stTy stVar args[2]! onDone onErr
      let fS ← lowerLoopStep dm stTy stVar args[3]! onDone onErr
      return pre ++ [.if_ cond tS fS]
    if c == ``Pure.pure && args.size == 4 then
      let inner ← normHead args[3]!
      if inner.isAppOf ``ForInStep.yield then
        let (pre, v) ← lowerVal inner.getAppArgs.back!
        return pre ++ [.assign [(stVar, v)], .continue_]
      if inner.isAppOf ``ForInStep.done then
        let (pre, v) ← lowerVal inner.getAppArgs.back!
        return pre ++ onDone v
    if c == ``Bind.bind && args.size == 6 then
      let ma ← normHead args[4]!
      let cont := args[5]!
      if (ma.isAppOf ``MonadExcept.throw || ma.isAppOf ``MonadExceptOf.throw) && ma.getAppNumArgs >= 5 then
        let (pre, ev) ← lowerVal ma.getAppArgs.back!
        return pre ++ onErr ev
      let (xNm, mkK) : Name × (Expr → Expr) := match cont.consumeMData with
        | .lam nm _ b _ => (nm, fun x => b.instantiate1 x)
        | _ => (`v, fun x => mkApp cont x)
      let irATy ← ty args[2]!
      return ← withLocalDeclD xNm args[2]! fun x => do
        let xnm ← bindVar x.fvarId! xNm irATy (isTemp := isTempBinder xNm)
        let rest ← lowerLoopStep dm stTy stVar (mkK x) onDone onErr
        match dm with
        | .id => lowerTo ma (.bind xnm irATy rest)
        | .except errTy => lowerTo ma (.bindExcept xnm irATy errTy rest onErr)
    -- Handle `casesOn` / non-recursive `rec` inside loop steps (e.g. `match log[i]?`, `match x with | ⟨x, _⟩ =>`)
    let env ← getEnv
    if Lean.isCasesOnRecursor env c || isRecursor env c then
      return ← lowerCasesOnWith c args (fun armBody => lowerLoopStep dm stTy stVar armBody onDone onErr)
  throwError "unsupported expression inside `forIn` body: `{← ppExpr e}`"

partial def lowerCasesOn (c : Name) (args : Array Expr) (dest : Dest) : FnM (List Stmt) :=
  lowerCasesOnWith c args (fun body => lowerTo body dest)

/-- Lower `T.casesOn` or non-recursive `T.rec` (including nested/mutual inductives
with multiple motives and minor premises), running `cont` on each branch body. -/
partial def lowerCasesOnWith (c : Name) (args : Array Expr) (cont : Expr → FnM (List Stmt)) : FnM (List Stmt) := do
  let env ← getEnv
  let recVal? := match env.find? c with | some (.recInfo rv) => some rv | _ => none
  let isRec := recVal?.isSome
  let indName := c.getPrefix
  let splitArgs (numParams nCtors : Nat) : Expr × Array Expr × Array Expr :=
    match recVal? with
    | some rv =>
      let firstMinor := rv.getFirstMinorIdx
      let majorIdx := rv.getMajorIdx
      let alts := args.extract firstMinor (firstMinor + nCtors)
      let scrut := args[majorIdx]!
      let extra := args.extract (majorIdx + 1) args.size
      (scrut, alts, extra)
    | none =>
      let scrut := args[numParams + 1]!
      let alts := args.extract (numParams + 2) (numParams + 2 + nCtors)
      let extra := args.extract (numParams + 2 + nCtors) args.size
      (scrut, alts, extra)
  -- Exact count of inductive hypothesis binders for the `i`-th minor of `rv`
  let minorNIh (i nFields : Nat) : Nat :=
    match recVal? with
    | none => 0
    | some rv => Id.run do
      let mut t := rv.type
      let skip := rv.numParams + rv.numMotives + i
      for _ in [0:skip] do
        match t with | .forallE _ _ b _ => t := b | _ => return 0
      match t with
      | .forallE _ minorTy _ _ =>
        let mut ar := 0
        let mut m := minorTy
        while true do
          match m with | .forallE _ _ b _ => ar := ar + 1; m := b | _ => break
        return ar - nFields
      | _ => return 0
  let finishArm (arm : Expr) (nIh : Nat) (extra : Array Expr) : FnM Expr := do
    let mut cur := arm.consumeMData
    if isRec then
      for _ in [0:nIh] do
        match cur with
        | .lam _ _ b _ =>
          if b.hasLooseBVar 0 then throwError "recursive hypothesis used in `{c}` (not a case split)"
          cur := b.instantiate1 (.const ``Unit.unit [])
        | _ => break
    return (mkAppN cur extra).headBeta
  let bindScrut (pre : List Stmt) (scV : Leanto.IR.Expr) (scTy : Ty) : FnM (List Stmt × Leanto.IR.Expr) := do
    match scV with
    | .var _ => return (pre, scV)
    | _ =>
      let nm ← fresh `scrut (isTemp := false)
      return (pre ++ [.let_ nm scTy scV], .var nm)
  match indName with
  | ``Unit | ``PUnit =>
    let (_, alts, extra) := splitArgs 0 1
    cont (← finishArm alts[0]! 0 extra)
  | ``Bool | ``Decidable =>
    let numP := if indName == ``Decidable then 1 else 0
    let (scrut, alts, extra) := splitArgs numP 2
    let (pre, cond) ← lowerVal scrut
    let fBody ← lambdaTelescope alts[0]! fun _ b => cont (mkAppN b extra).headBeta
    let tBody ← lambdaTelescope alts[1]! fun _ b => cont (mkAppN b extra).headBeta
    return pre ++ [.if_ cond tBody fBody]
  | ``Nat =>
    let (scrut, alts, extra) := splitArgs 0 2
    let (pre, scV) ← lowerVal scrut
    let (pre, scV) ← bindScrut pre scV .nat
    let zS ← cont (← finishArm alts[0]! 0 extra)
    let sArm := alts[1]!.consumeMData
    let sS ← match sArm with
      | .lam nm t b _ =>
        withLocalDeclD nm t fun x => do
          let vnm ← bindVar x.fvarId! nm .nat
          let body ← finishArm (b.instantiate1 x) (minorNIh 1 1) extra
          let rest ← cont body
          pure (.let_ vnm .nat (.prim "nat_sub" [scV, .lit (.nat 1)]) :: rest)
      | _ => cont (← finishArm (mkApp sArm (.lit (.natVal 0))) (minorNIh 1 1) extra)
    return pre ++ [.if_ (.prim "nat_eq" [scV, .lit (.nat 0)]) zS sS]
  | ``Int =>
    let (scrut, alts, extra) := splitArgs 0 2
    let (pre, scV) ← lowerVal scrut
    let (pre, scV) ← bindScrut pre scV .int
    let side (arm : Expr) (val : Leanto.IR.Expr) : FnM (List Stmt) := do
      match arm.consumeMData with
      | .lam nm t b _ =>
        withLocalDeclD nm t fun x => do
          let vnm ← bindVar x.fvarId! nm .nat
          let body ← finishArm (b.instantiate1 x) 0 extra
          let rest ← cont body
          if (Leanto.IR.countBlock none {} rest).contains vnm then
            return .let_ vnm .nat val :: rest
          else
            return rest
      | _ => cont (← finishArm (mkApp arm (.lit (.natVal 0))) 0 extra)
    let nonNeg ← side alts[0]! (.prim "int_to_nat" [scV])
    let neg ← side alts[1]! (.prim "int_to_nat" [.prim "int_sub" [.prim "int_neg" [scV], .lit (.nat 1)]])
    return pre ++ [.if_ (.prim "int_le" [.lit (.nat 0), scV]) nonNeg neg]
  | ``Option =>
    let aTyExpr := args[0]!
    let aTy ← ty aTyExpr
    let (scrut, alts, extra) := splitArgs 1 2
    let (pre, scV) ← lowerVal scrut
    let (pre, scV) ← bindScrut pre scV (.option aTy)
    let nS ← cont (← finishArm alts[0]! 0 extra)
    let (xnm, sS) ← peelOneBinderWith alts[1]! aTyExpr aTy (minorNIh 1 1) extra cont
    return pre ++ [.match_ scV (.option aTy) [.mk "none" [] nS, .mk "some" [("val", xnm)] sS] none]
  | ``List =>
    let aTyExpr := args[0]!
    let aTy ← ty aTyExpr
    let listTyExpr := mkApp (.const ``List [.zero]) aTyExpr
    let (scrut, alts, extra) := splitArgs 1 2
    let (pre, scV) ← lowerVal scrut
    let (pre, scV) ← bindScrut pre scV (.list aTy)
    let nS ← cont (← finishArm alts[0]! 0 extra)
    let (hnm, tnm, cS) ← peelTwoBindersWith alts[1]! aTyExpr aTy listTyExpr (.list aTy) (minorNIh 1 2) extra cont
    return pre ++ [.match_ scV (.list aTy) [.mk "nil" [] nS, .mk "cons" [("head", hnm), ("tail", tnm)] cS] none]
  | ``Except =>
    let eTyExpr := args[0]!; let aTyExpr := args[1]!
    let eTy ← ty eTyExpr; let aTy ← ty aTyExpr
    let (scrut, alts, extra) := splitArgs 2 2
    let (pre, scV) ← lowerVal scrut
    let (pre, scV) ← bindScrut pre scV (.except eTy aTy)
    let (enm, eS) ← peelOneBinderWith alts[0]! eTyExpr eTy (minorNIh 0 1) extra cont
    let (anm, oS) ← peelOneBinderWith alts[1]! aTyExpr aTy (minorNIh 1 1) extra cont
    return pre ++ [.match_ scV (.except eTy aTy) [.mk "error" [("error", enm)] eS, .mk "ok" [("ok", anm)] oS] none]
  | ``Prod | ``MProd | ``PProd =>
    let aTyExpr := args[0]!; let bTyExpr := args[1]!
    let (scrut, alts, extra) := splitArgs 2 1
    let (pre, scV) ← lowerVal scrut
    let aErased ← isErasedType aTyExpr
    let bErased ← isErasedType bTyExpr
    if !aErased && !bErased then
      let aTy ← ty aTyExpr; let bTy ← ty bTyExpr
      let (pre, scV) ← bindScrut pre scV (.prod aTy bTy)
      let (anm, bnm, bodyS) ← peelTwoBindersWith alts[0]! aTyExpr aTy bTyExpr bTy (minorNIh 0 2) extra cont
      let used := Leanto.IR.countBlock none {} bodyS
      let mut lets : List Stmt := []
      if used.contains anm then lets := lets ++ [.let_ anm aTy (.prim "prod_fst" [scV])]
      if used.contains bnm then lets := lets ++ [.let_ bnm bTy (.prim "prod_snd" [scV])]
      return pre ++ lets ++ bodyS
    else
      -- `PProd` where one component is a `Prop` (erased)
      match alts[0]!.consumeMData with
      | .lam n1 t1 (.lam n2 t2 b _) _ =>
        withLocalDeclD n1 t1 fun x1 =>
          withLocalDeclD n2 t2 fun x2 => do
            let mut lets : List Stmt := []
            if !aErased then
              let aTy ← ty aTyExpr
              let v1 ← bindVar x1.fvarId! n1 aTy
              lets := lets ++ [.let_ v1 aTy (.prim "prod_fst" [scV])]
            if !bErased then
              let bTy ← ty bTyExpr
              let v2 ← bindVar x2.fvarId! n2 bTy
              lets := lets ++ [.let_ v2 bTy (.prim "prod_snd" [scV])]
            let body ← finishArm ((b.instantiate1 x2).instantiate1 x1) (minorNIh 0 2) extra
            return pre ++ lets ++ (← cont body)
      | _ => cont (← finishArm alts[0]! (minorNIh 0 2) extra)
  | ``Subtype | ``Fin | ``Vector | ``String.Pos | ``String.Slice.Pos | ``Char | ``Leanto.Nat53 | ``Leanto.Int53 =>
    let numP := match indName with
      | ``Fin | ``String.Pos | ``String.Slice.Pos => 1
      | ``Subtype | ``Vector => 2
      | _ => 0
    let (scrut, alts, extra) := splitArgs numP 1
    let (pre, scV) ← lowerVal scrut
    let (valExpr, valTy) ← match indName with
      | ``Char => pure (Leanto.IR.Expr.prim "char_val" [scV], Ty.uint 32)
      | ``Leanto.Nat53 => pure (.prim "n53_to_nat" [scV], Ty.nat)
      | ``Leanto.Int53 => pure (.prim "i53_to_int" [scV], Ty.int)
      | _ => pure (scV, ← tyOfExpr scrut)
    -- Two fields: `(val, proof)` — bind `val`, erase `proof`
    let (vnm, bodyS) ← peelValAndProofWith alts[0]! (← inferType scrut) valTy (minorNIh 0 2) extra cont
    let used := Leanto.IR.countBlock none {} bodyS
    if used.contains vnm then
      return pre ++ [.let_ vnm valTy valExpr] ++ bodyS
    else
      return pre ++ bodyS
  | ``Array | ``String.Pos.Raw =>
    let numP := if indName == ``Array then 1 else 0
    let (scrut, alts, extra) := splitArgs numP 1
    let (pre, scV) ← lowerVal scrut
    let scTyExpr ← inferType scrut
    let scTy ← ty scTyExpr
    let (vnm, bodyS) ← peelOneBinderWith alts[0]! scTyExpr scTy (minorNIh 0 1) extra cont
    let used := Leanto.IR.countBlock none {} bodyS
    if used.contains vnm then
      return pre ++ [.let_ vnm scTy scV] ++ bodyS
    else
      return pre ++ bodyS
  | _ =>
    if indName == ``String.Slice then throwError slicePositionsError
    let info ← ensureType indName
    let nCtors := info.ctors.length
    let (scrut, alts, extra) := splitArgs info.numParams nCtors
    let (pre, scV) ← lowerVal scrut
    let scTy ← tyOfExpr scrut
    let (pre, scV) ← bindScrut pre scV scTy
    if info.isStruct then
      let (_, flds) := info.ctors.head!
      let (binds, bodyS) ← peelStructBindersWith alts[0]! flds scV (minorNIh 0 flds.length) extra cont
      return pre ++ binds ++ bodyS
    else
      let mut arms : List Arm := []
      for ((cname, flds), i) in info.ctors.zipIdx do
        let rawCtor := sanitizeField cname
        let nIh := minorNIh i flds.length
        let (bs, bS) ← peelCtorBindersWith alts[i]! flds nIh extra cont
        arms := arms ++ [.mk rawCtor bs bS]
      return pre ++ [.match_ scV scTy arms none]

partial def peelValAndProofWith (arm : Expr) (tExpr : Expr) (t : Ty) (nIh : Nat) (extra : Array Expr)
    (cont : Expr → FnM (List Stmt)) : FnM (String × List Stmt) := do
  match arm.consumeMData with
  | .lam nm fTy body _ =>
    withLocalDeclD nm fTy fun x => do
      let vnm ← bindVar x.fvarId! nm t
      let afterVal := body.instantiate1 x
      match afterVal.consumeMData with
      | .lam pnm pTy pbody _ =>
        withLocalDeclD pnm pTy fun px => do
          let mut cur := (pbody.instantiate1 px).consumeMData
          for _ in [0:nIh] do
            match cur with
            | .lam _ _ b _ => cur := b.instantiate1 (.const ``Unit.unit [])
            | _ => break
          return (vnm, ← cont (mkAppN cur extra).headBeta)
      | _ =>
        let mut cur := afterVal.consumeMData
        for _ in [0:nIh] do
          match cur with
          | .lam _ _ b _ => cur := b.instantiate1 (.const ``Unit.unit [])
          | _ => break
        return (vnm, ← cont (mkAppN cur extra).headBeta)
  | _ =>
    withLocalDeclD `v tExpr fun x => do
      let vnm ← bindVar x.fvarId! `v t
      return (vnm, ← cont (mkAppN (mkApp2 arm x (.const ``Unit.unit [])) extra).headBeta)

partial def peelOneBinderWith (arm : Expr) (tExpr : Expr) (t : Ty) (nIh : Nat) (extra : Array Expr)
    (cont : Expr → FnM (List Stmt)) : FnM (String × List Stmt) := do
  let (nm, bFn) : Name × (Expr → Expr) := match arm.consumeMData with
    | .lam nm _ b _ => (nm, fun x => b.instantiate1 x)
    | _ => (`v, fun x => mkApp arm x)
  withLocalDeclD nm tExpr fun x => do
    let vnm ← bindVar x.fvarId! nm t
    let mut cur := (bFn x).consumeMData
    for _ in [0:nIh] do
      match cur with
      | .lam _ _ b _ => cur := b.instantiate1 (.const ``Unit.unit [])
      | _ => break
    let body ← cont (mkAppN cur extra).headBeta
    return (vnm, body)

partial def peelTwoBindersWith (arm : Expr) (t1E : Expr) (t1 : Ty) (t2E : Expr) (t2 : Ty) (nIh : Nat)
    (extra : Array Expr) (cont : Expr → FnM (List Stmt)) : FnM (String × String × List Stmt) := do
  let (n1, n2, bFn) : Name × Name × (Expr → Expr → Expr) := match arm.consumeMData with
    | .lam n1 _ (.lam n2 _ b _) _ => (n1, n2, fun x y => (b.instantiate1 y).instantiate1 x)
    | _ => (`a, `b, fun x y => mkApp2 arm x y)
  withLocalDeclD n1 t1E fun x1 =>
    withLocalDeclD n2 t2E fun x2 => do
      let v1 ← bindVar x1.fvarId! n1 t1
      let v2 ← bindVar x2.fvarId! n2 t2
      let mut cur := (bFn x1 x2).consumeMData
      for _ in [0:nIh] do
        match cur with
        | .lam _ _ b _ => cur := b.instantiate1 (.const ``Unit.unit [])
        | _ => break
      let body ← cont (mkAppN cur extra).headBeta
      return (v1, v2, body)

partial def peelStructBindersWith (arm : Expr) (flds : List (Option String)) (scV : Leanto.IR.Expr)
    (nIh : Nat) (extra : Array Expr) (cont : Expr → FnM (List Stmt)) : FnM (List Stmt × List Stmt) := do
  let rec go (cur : Expr) (rest : List (Option String)) (binds : List Stmt) : FnM (List Stmt × List Stmt) := do
    match rest, cur.consumeMData with
    | [], e =>
      let mut cur := e.consumeMData
      for _ in [0:nIh] do
        match cur with
        | .lam _ _ b _ => cur := b.instantiate1 (.const ``Unit.unit [])
        | _ => break
      let bodyS ← cont (mkAppN cur extra).headBeta
      let used := Leanto.IR.countBlock none {} bodyS
      let binds := binds.filter fun
        | .let_ nm _ _ => used.contains nm
        | _ => true
      return (binds, bodyS)
    | none :: rs, .lam nm fTy b _ =>
      withLocalDeclD nm fTy fun x => go (b.instantiate1 x) rs binds
    | some fname :: rs, .lam nm fTy b _ =>
      let irT ← ty fTy
      withLocalDeclD nm fTy fun x => do
        let vnm ← bindVar x.fvarId! nm irT
        go (b.instantiate1 x) rs (binds ++ [.let_ vnm irT (.field scV fname)])
    | _, e => return (binds, ← cont (mkAppN e extra).headBeta)
  go arm flds []

partial def peelCtorBindersWith (arm : Expr) (flds : List (Option String)) (nIh : Nat) (extra : Array Expr)
    (cont : Expr → FnM (List Stmt)) : FnM (List (String × String) × List Stmt) := do
  let rec go (cur : Expr) (rest : List (Option String)) (bs : List (String × String)) :
      FnM (List (String × String) × List Stmt) := do
    match rest, cur.consumeMData with
    | [], e =>
      let mut cur := e.consumeMData
      for _ in [0:nIh] do
        match cur with
        | .lam _ _ b _ => cur := b.instantiate1 (.const ``Unit.unit [])
        | _ => break
      return (bs, ← cont (mkAppN cur extra).headBeta)
    | none :: rs, .lam nm fTy b _ =>
      withLocalDeclD nm fTy fun x => go (b.instantiate1 x) rs bs
    | some fname :: rs, .lam nm fTy b _ =>
      let irT ← ty fTy
      withLocalDeclD nm fTy fun x => do
        let vnm ← bindVar x.fvarId! nm irT
        go (b.instantiate1 x) rs (bs ++ [(fname, vnm)])
    | _, e => return (bs, ← cont (mkAppN e extra).headBeta)
  go arm flds []

end

/-! ## Function-level metadata helpers (`erasedRequirements`, `curriedArity`, `unnamedParams`) -/

/-- Hypotheses and refined parameter types (`Fin n`, `Subtype`) of `n`, pretty-printed. -/
def erasedRequirements (n : Name) : MetaM (List String) := do
  let some ci := (← getEnv).find? n | return []
  try
    forallTelescope ci.type fun xs _ => do
      let mut out := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        if d.binderInfo.isInstImplicit then continue
        let t ← instantiateMVars d.type
        let refined := t.isAppOf ``Fin || t.isAppOf ``Subtype
        if (← isProp t) || refined then
          out := out.push s!"{d.userName.eraseMacroScopes} : {← ppExpr t}"
      return out.toList
  catch _ => return []

/-- How many trailing value parameters of `n` are in its result arrow type and bound
by an explicit `fun` in its body (`def adder (k : Nat) : Nat → Nat := fun x => x + k`). -/
def curriedArity (n : Name) : MetaM Nat := do
  let some ci := (← getEnv).find? n | return 0
  try
    forallTelescope ci.type fun xs _ => do
      let mut k := 0
      for x in xs.reverse do
        let d ← x.fvarId!.getDecl
        let arrow := d.userName.hasMacroScopes && (extractMacroScopes d.userName).ctx == `_internal
        if !arrow then break
        let t ← instantiateMVars d.type
        if !d.binderInfo.isExplicit || (← isProp t) || t.isSort || (t.isForall && t.getForallBody.isSort) then
          return 0
        k := k + 1
      if k == 0 then return 0
      let some v := ci.value? | return 0
      let rec lams (e : Expr) (acc : Array Name) : Array Name := match e with
        | .lam b _ body _ => lams body (acc.push b)
        | .mdata _ e => lams e acc
        | _ => acc
      let names := lams v #[]
      if names.size < xs.size then return 0
      if (names.extract (xs.size - k) xs.size).any (·.hasMacroScopes) then return 0
      return k
  catch _ => return 0

/-- Which of `n`'s parameters were not named in source (`x✝` from pattern-matching defs). -/
def unnamedParams (n : Name) : CoreM (Array Bool) := do
  let some v := ((← getEnv).find? n).bind (·.value?) | return #[]
  let rec lams (e : Expr) (acc : Array Bool) : Array Bool := match e with
    | .lam b _ body _ => lams body (acc.push b.hasMacroScopes)
    | .mdata _ e => lams e acc
    | _ => acc
  return lams v #[]

/-- Name an unnamed parameter after its user-defined type (`event`, not `x`). -/
def paramBinder (binder : Name) (t : Ty) (unnamed : Bool) : CoreM Name := do
  let anon := unnamed || match binder.eraseMacroScopes with
    | .num (.str .anonymous "x") _ => true
    | _ => binder.hasMacroScopes && localBase binder == "x"
  unless anon do return binder
  let .named c _ := t | return binder
  if let some idx := (← getEnv).getModuleIdxFor? c then
    let mod := (← getEnv).header.moduleNames[idx.toNat]!
    if [`Init, `Std, `Lean, `Lake, `Leanto].contains mod.getRoot then return binder
  let .str _ s := c.eraseMacroScopes | return binder
  match s.toList with
  | h :: t => if h.isAlpha then return Name.mkSimple (String.ofList (h.toLower :: t)) else return binder
  | [] => return binder

/-- Eta-expand `fnExpr` so it has at least `targetArity` leading lambdas (matching `applyConst`). -/
partial def etaExpandFnExpr (targetArity : Nat) (fnExpr : Expr) : MetaM Expr := do
  lambdaTelescope fnExpr fun xs body => do
    if xs.size >= targetArity then return fnExpr
    let bodyTy ← inferType body
    let rem := targetArity - xs.size
    forallBoundedTelescope bodyTy (some rem) fun extraXs _ => do
      mkLambdaFVars (xs ++ extraXs) (mkAppN body extraXs)

/-- Instantiate universe level params of `ci` to concrete levels (`Level.one` for `Sort u`,
`Level.zero` for `Type u`), used when substituting concrete `Type 0` shapes into `_boxed` copies. -/
def concreteLevelsFor (ci : ConstantInfo) : List Level :=
  let sortParams : List Name := Id.run do
    let mut ps := []
    let mut e := ci.type
    while true do
      match e with
      | .forallE _ (.sort (.param u)) b _ => ps := u :: ps; e := b
      | .forallE _ _ b _ => e := b
      | _ => break
    return ps
  ci.levelParams.map fun u => if sortParams.contains u then Level.one else Level.zero

/-! ## Top-level function lowering (`lowerFn`) -/

/-- Walk the leading lambdas of `fnExpr`, substituting `key[i]` directly when present,
then lower the body to a `FnDecl`. -/
partial def walkFnParams (n src : Name) (exported hasInst noLoop plain : Bool)
    (unnamed : Array Bool) (xtps : List String) (key : Array (Option Expr))
    (cur : Expr) (i : Nat) (tps : List String) (vps : List (String × Ty)) :
    FnM (FnDecl × Std.HashMap String Ty) := do
  match cur.consumeMData with
  | .lam nm domTy body _ =>
    if let some (some tExpr) := key[i]? then
      walkFnParams n src exported hasInst noLoop plain unnamed xtps key (body.instantiate1 tExpr) (i + 1) tps vps
    else
      withLocalDeclD nm domTy fun x => do
        let ld ← x.fvarId!.getDecl
        if ← isProp ld.type then
          walkFnParams n src exported hasInst noLoop plain unnamed xtps key (body.instantiate1 x) (i + 1) tps vps
        else if (← whnfR ld.type).isSort then
          let tnm ← fresh ld.userName
          modify fun s => { s with tyVars := s.tyVars.insert x.fvarId! tnm }
          walkFnParams n src exported hasInst noLoop plain unnamed xtps key (body.instantiate1 x) (i + 1) (tps ++ [tnm]) vps
        else if ← isErasedType ld.type then
          walkFnParams n src exported hasInst noLoop plain unnamed xtps key (body.instantiate1 x) (i + 1) tps vps
        else
          let irT ← ty ld.type
          let pBinder ← paramBinder ld.userName irT (unnamed[i]?.getD false)
          let vnm ← bindVar x.fvarId! pBinder irT
          walkFnParams n src exported hasInst noLoop plain unnamed xtps key (body.instantiate1 x) (i + 1) tps (vps ++ [(vnm, irT)])
  | body =>
    let ret ← tyOfExpr body
    let irBody ← withReader (fun c => { c with selfParams := vps.map (·.1), noLoop }) (lowerTo body .ret)
    let st ← get
    let irBody := Leanto.IR.inlineTemps st.temps (Leanto.IR.simpBool (Leanto.IR.inlineTemps st.temps irBody))
    let irBody := Leanto.IR.dropDead (Leanto.IR.mapExprs Leanto.IR.dropUnitStoresE irBody)
    let irBody := if st.loops then Leanto.IR.cursorize vps st.used [.loop irBody] else irBody
    let doc ← Lean.findDocString? (← getEnv) src
    let requires ← if exported && !hasInst then erasedRequirements src else pure []
    let curried ← if exported && !hasInst then curriedArity src else pure 0
    let f : FnDecl := {
      name := n, typeParams := tps ++ xtps, params := vps, ret, body := irBody,
      source := ← sourceLoc? src, exported, doc, requires,
      curried := min curried vps.length
    }
    let tys := st.names.fold (init := ({} : Std.HashMap String Ty)) fun m id v =>
      match st.tys[id]? with | some t => m.insert v t | none => m
    if plain then return (f, tys)
    return ((Leanto.IR.unrecurse f tys).getD f, tys)

/-- Lower one function `n` (or a `_boxed` monomorphized instance of `src`) into a `FnDecl`. -/
def lowerFn (n : Name) (exported : Bool) : M FnDecl := do
  let inst := (← get).insts.find? n
  let src := match inst with | some (b, _) => b | none => n
  checkTrust src
  let env ← getEnv
  -- Reject `partial`, `opaque`, `unsafe` explicitly
  match env.find? src with
  | some (.opaqueInfo _) =>
    throwError "`partial` (and `opaque`) definitions (`{src}`) are not supported: Lean proves nothing about them, so no spec can hold of them"
  | some (.defnInfo dv) =>
    if dv.safety == .unsafe then
      throwError "`unsafe` definitions (`{src}`) are not supported: Lean does not check them, and proofs cannot see into them. Write it as an ordinary (safe) definition"
  | _ => pure ()
  let ci ← getConstInfo src
  let concreteLvls := if inst.isSome then some (concreteLevelsFor ci) else none
  let rawFnExpr ← match ← getUnfoldEqnFor? src with
    | some eqName =>
      let eqCi ← getConstInfo eqName
      let eqTy := match concreteLvls with
        | some lvls =>
          if eqCi.levelParams.length == lvls.length then eqCi.type.instantiateLevelParams eqCi.levelParams lvls
          else eqCi.type.instantiateLevelParams eqCi.levelParams (eqCi.levelParams.map fun _ => Level.zero)
        | none => eqCi.type
      forallTelescope eqTy fun xs eq => do
        match eq.eq? with
        | some (_, _, rhs) => mkLambdaFVars xs rhs
        | none => throwError "unfold equation `{eqName}` is not an equality"
    | none =>
      match ci.value? with
      | some v =>
        match concreteLvls with
        | some lvls => pure (v.instantiateLevelParams ci.levelParams lvls)
        | none => pure v
      | none => throwError "`{src}` is implemented natively (`@[extern]`); not supported"
  let targetArity ← forallTelescopeReducing ci.type fun xs _ => pure xs.size
  let fnExpr ← etaExpandFnExpr targetArity rawFnExpr
  let unnamed ← if inst.isNone then unnamedParams src else pure #[]
  let go (noLoop := false) (plain := false) : FnM (FnDecl × Std.HashMap String Ty) := do
    let instVarNames := ((← getThe State).instVars.find? n).getD #[]
    let rec withExtraTyVars (idx : Nat) (extra : Array Expr) (xtps : List String) :
        FnM (FnDecl × Std.HashMap String Ty) := do
      if h : idx < instVarNames.size then
        let nm := instVarNames[idx]
        withLocalDeclD nm (mkSort Level.one) fun x => do
          let xNm ← fresh nm
          modify fun s => { s with tyVars := s.tyVars.insert x.fvarId! xNm }
          withExtraTyVars (idx + 1) (extra.push x) (xtps ++ [xNm])
      else
        let key := ((inst.map (·.2)).getD #[]).map (·.map (·.instantiateRev extra))
        walkFnParams n src exported inst.isSome noLoop plain unnamed xtps key fnExpr 0 [] []
    withExtraTyVars 0 #[] []
  let (f, tys) ← (go (noLoop := false)).run { self := n, selfParams := [] } |>.run' {}
  -- Keep recursive if a lambda captures a loop parameter
  let captured := Leanto.IR.lambdaRefsBlock false {} f.body
  let (f, tys) ←
    if f.params.any (captured.contains ·.1) && f.body.any (· matches .loop _ | .var_ ..) then
      (go (noLoop := true)).run { self := n, selfParams := [], noLoop := true } |>.run' {}
    -- Mixed tail + non-tail recursion: re-lower without loop so `Unrecurse` turns both into one loop
    else if f.body.any (· matches .loop _) && (Leanto.IR.selfCallsBlock n f.body).getD 0 > 0 then
      let (g, gtys) ← (go (noLoop := true)).run { self := n, selfParams := [], noLoop := true } |>.run' {}
      pure <| if (Leanto.IR.selfCallsBlock n g.body).getD 1 == 0 then (g, gtys) else (f, tys)
    else pure (f, tys)
  let plain ← if Leanto.IR.hasLoop f.body then
      (go (noLoop := true) (plain := true)).run { self := n, selfParams := [], noLoop := true } |>.run' {}
    else pure (f, tys)
  modify fun s => { s with plain := s.plain.insert n (plain.1.body, plain.2) }
  return f

end Leanto.MetaLower
