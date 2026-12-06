import Lean
import Leanto.IR
import Leanto.Bounded
import Leanto.Impl
import Leanto.Json

/-!
# Lowering: runtime primitives

The library functions that lower to a runtime primitive (`prims`, the typed
and boxed tables), and the checks on `Std.HashMap`/`HashSet` operations whose
results would depend on the hash table's layout. Part of `Leanto.Lower`
(Leanto/Lower.lean).
-/

namespace Leanto.Lower

open Lean Compiler LCNF
open Leanto.IR (Ty Stmt Arm Field Ctor TypeDecl FnDecl SourceLoc Refine Invariant)

/-! ## Runtime primitives -/

/-- Library functions that map to a runtime primitive. Arguments are the
function's value arguments, in order (type arguments and proofs dropped). -/
def prims : List (Name × String) := [
  -- `Leanto.Nat53`, `Leanto.Int53` (Leanto/Bounded.lean): the host's numbers
  (``Leanto.Nat53.ofNat, "n53_of_nat"), (``Leanto.Nat53.mk, "n53_of_nat"),
  (``Leanto.Nat53.add, "n53_add"), (``Leanto.Nat53.sub, "n53_sub"), (``Leanto.Nat53.mul, "n53_mul"),
  (``Leanto.Nat53.div, "n53_div"), (``Leanto.Nat53.mod, "n53_mod"),
  (``Leanto.Nat53.min, "n53_min"), (``Leanto.Nat53.max, "n53_max"),
  (``Leanto.Nat53.decEq, "n53_eq"), (``Leanto.Nat53.decLt, "n53_lt"), (``Leanto.Nat53.decLe, "n53_le"),
  (``Leanto.Nat53.instDecidableLt, "n53_lt"), (``Leanto.Nat53.instDecidableLe, "n53_le"),
  (``Leanto.Nat53.toInt53, "n53_to_i53"),
  (``Leanto.Int53.ofInt, "i53_of_int"), (``Leanto.Int53.ofNat, "i53_of_nat"), (``Leanto.Int53.mk, "i53_of_int"),
  (``Leanto.Int53.neg, "i53_neg"),
  (``Leanto.Int53.add, "i53_add"), (``Leanto.Int53.sub, "i53_sub"), (``Leanto.Int53.mul, "i53_mul"),
  (``Leanto.Int53.div, "i53_div"), (``Leanto.Int53.mod, "i53_mod"),
  (``Leanto.Int53.min, "i53_min"), (``Leanto.Int53.max, "i53_max"),
  (``Leanto.Int53.decEq, "i53_eq"), (``Leanto.Int53.decLt, "i53_lt"), (``Leanto.Int53.decLe, "i53_le"),
  (``Leanto.Int53.instDecidableLt, "i53_lt"), (``Leanto.Int53.instDecidableLe, "i53_le"),
  (``Leanto.Int53.toNat53, "i53_to_n53"),
  (``Nat.add, "nat_add"), (``Nat.sub, "nat_sub"), (``Nat.mul, "nat_mul"),
  (``Nat.div, "nat_div"), (``Nat.mod, "nat_mod"),
  (``Nat.decEq, "nat_eq"), (``Nat.beq, "nat_eq"), (``Nat.decLt, "nat_lt"),
  (``Nat.decLe, "nat_le"), (``Nat.blt, "nat_lt"), (``Nat.ble, "nat_le"),
  (``instDecidableEqNat, "nat_eq"),
  (``String.append, "string_append"), (``String.Internal.append, "string_append"),
  (``String.length, "string_length"),
  (``Nat.shiftRight, "nat_shr"), (``Nat.shiftLeft, "nat_shl"),
  (``Nat.max, "nat_max"), (``Nat.min, "nat_min"),
  (``Nat.pow, "nat_pow"), (``Nat.land, "nat_land"), (``Nat.lor, "nat_lor"), (``Nat.xor, "nat_xor"),
  (``List.filterMap, "list_filter_map"), (``List.filterMapTR, "list_filter_map"), (``List.eraseIdx, "list_erase_idx"),
  (``List.range, "list_range"), (``List.headD, "list_head_d"),
  (``List.get!Internal, "list_get_bang"), (``Array.get!Internal, "list_get_bang"),
  (``Array.set!, "array_set"), (``Array.setIfInBounds, "array_set"),
  -- with a proof that the index is in bounds (erased): the same update
  (``Array.set, "array_set"),
  (``String.decEq, "string_eq"), (``String.Slice.beq, "string_eq"), (``instDecidableEqString, "string_eq"),
  -- lexicographic by code point
  (``String.decidableLT, "string_lt"),
  (``and, "bool_and"), (``or, "bool_or"), (``not, "bool_not"),
  (``Bool.Internal.and, "bool_and"), (``Bool.Internal.or, "bool_or"), (``Bool.Internal.not, "bool_not"),
  (``instDecidableEqBool, "bool_eq"), (``Bool.decEq, "bool_eq"),
  -- `Decidable` is a `Bool` at run time
  (``instDecidableNot, "bool_not"), (``instDecidableAnd, "bool_and"), (``instDecidableOr, "bool_or"),
  (``List.foldl, "list_foldl"), (``List.map, "list_map"), (``List.length, "list_length"),
  (``List.reverse, "list_reverse"), (``List.append, "list_append"),
  (``List.filter, "list_filter"), (``List.any, "list_any"), (``List.all, "list_all"),
  (``List.find?, "list_find"), (``List.isEmpty, "list_is_empty"), (``List.head?, "list_head"),
  (``List.take, "list_take"), (``List.drop, "list_dropn"), (``List.zip, "list_zip"),
  (``List.replicate, "list_replicate"), (``List.getLast?, "list_last"),
  (``List.zipWith, "list_zip_with"), (``List.partition, "list_partition"),
  -- the tail-recursive versions Lean's compiler substitutes (`@[csimp]`
  -- lemmas such as `List.append_eq_appendTR`): through their definitions they
  -- would rebuild the list on every call (`acc ++ [x]` in a loop is then
  -- quadratic) and pull library helpers into the output
  (``List.appendTR, "list_append"), (``List.lengthTR, "list_length"),
  (``List.mapTR, "list_map"), (``List.filterTR, "list_filter"),
  (``List.takeTR, "list_take"), (``List.replicateTR, "list_replicate"),
  (``List.zipWithTR, "list_zip_with"), (``List.eraseIdxTR, "list_erase_idx"),
  (``List.MergeSort.Internal.mergeSortTR, "list_merge_sort"),
  (``Option.map, "option_map"), (``Option.getD, "option_get_d"),
  (``Option.isSome, "option_is_some"), (``Option.isNone, "option_is_none"),
  (``Nat.repr, "nat_repr"), (``Nat.reprFast, "nat_repr"), (``Int.repr, "int_repr"),
  (``String.intercalate, "string_intercalate"),
  -- `List` and `Array` share a representation (an immutable array), so the
  -- conversions are identities. The tail-recursive (`@[csimp]`) library
  -- implementations use these.
  (``Array.push, "array_push"), (``Array.size, "array_size"),
  (``Array.mkEmpty, "array_empty"), (``Array.emptyWithCapacity, "array_empty"),
  (``Array.empty, "array_empty"),
  (``Array.toList, "array_to_list"), (``List.toArray, "array_to_list"),
  (``Array.toListAppend, "list_append"), (``List.toArrayAux, "array_to_list_aux"),
  (``Array.getInternal, "array_get"),
  -- the size and index of the loop `for x in arr` compiles to
  -- (`Array.forIn'Unsafe`): `Nat`s (`loopIndexVars`), converted where a
  -- `USize` (a `UInt64`) is wanted instead (`lowerUSize?`)
  (``Array.usize, "array_size"), (``Array.uget, "array_get"),
  -- `Array` library functions are written over `Id` monads (`anyM`,
  -- `foldlM`), so they get native mappings. Those with `start`/`stop`
  -- arguments take them as the last two.
  (``Array.map, "list_map"), (``Array.append, "list_append"), (``Array.isEmpty, "list_is_empty"),
  (``Array.reverse, "list_reverse"), (``Array.back?, "list_last"),
  (``Array.all, "array_all"), (``Array.any, "array_any"), (``Array.foldl, "array_foldl"),
  (``Array.filter, "array_filter"), (``Array.extract, "array_extract"),
  (``Array.modify, "array_modify"), (``Array.eraseIdx!, "array_erase_idx_bang"),
  (``Array.eraseIdx, "list_erase_idx"), (``Array.eraseIdxIfInBounds, "list_erase_idx"),
  (``Array.replicate, "list_replicate"), (``Array.range, "list_range"),
  (``Array.getD, "array_get_d"), (``List.getD, "array_get_d"),
  (``List.mergeSort, "list_merge_sort"),
  -- written over `Id` monads (`mapIdxM`) or with `Type u` arguments
  -- (`Array.foldr`) in the library: mapped natively
  (``List.foldr, "list_foldr"), (``List.foldrTR, "list_foldr"),
  (``Array.mapIdx, "list_map_idx"), (``List.mapIdx, "list_map_idx"),
  (``List.zipIdx, "list_zip_idx"), (``List.zipIdxTR, "list_zip_idx"), (``Array.zipIdx, "list_zip_idx"),
  -- `Char` is a Unicode scalar value (docs/design.md §3.3); strings are
  -- mapped as whole-string operations, never through `String.Pos` (UTF-8
  -- byte offsets)
  (``Char.ofNat, "char_of_nat"), (``Char.ofNatAux, "char_of_nat"), (``Char.toNat, "char_to_nat"),
  (``Char.val, "char_val"),
  (``Char.instDecidableLt, "char_lt"), (``Char.instDecidableLe, "char_le"),
  (``instDecidableEqChar, "char_eq"),
  (``String.toListImpl, "string_to_list"), (``String.toList, "string_to_list"),
  (``String.mk, "string_of_list"), (``String.ofList, "string_of_list"),
  (``String.push, "string_push"), (``String.singleton, "string_singleton"),
  (``String.splitOn, "string_split_on"),
  -- `ByteArray` is an `Array UInt8`; `toUTF8` is the string's UTF-8 bytes
  (``String.toUTF8, "string_to_utf8"), (``String.toByteArray, "string_to_utf8"),
  (``ByteArray.foldl, "array_foldl"), (``ByteArray.size, "array_size")
]

/-- `Int` primitives (arbitrary precision; `/` and `%` are Euclidean). -/
def intPrims : List (Name × String) := [
  (``Int.add, "int_add"), (``Int.sub, "int_sub"), (``Int.mul, "int_mul"), (``Int.neg, "int_neg"),
  (``Int.ediv, "int_div"), (``Int.emod, "int_mod"), (``Int.ofNat, "int_of_nat"),
  (``Int.toNat, "int_to_nat"), (``Int.natAbs, "int_nat_abs"),
  (``Int.decEq, "int_eq"), (`Int.instDecidableEq, "int_eq"), (``Int.decLt, "int_lt"),
  (``Int.decLe, "int_le")]

/-- Fixed-width unsigned primitives, `uint<bits>_<op>`; results wrap. -/
def uintPrims : List (Name × String) := Id.run do
  let mut out := #[]
  -- `USize` is a `UInt64`: Lean's on 64-bit platforms, the only ones
  -- leanto supports (docs/limitations.md)
  for (ty, bits) in [(`UInt8, 8), (`UInt16, 16), (`UInt32, 32), (`UInt64, 64), (`USize, 64)] do
    for (op, p) in [("add", "add"), ("sub", "sub"), ("mul", "mul"), ("div", "div"), ("mod", "mod"),
        ("land", "and"), ("lor", "or"), ("xor", "xor"), ("shiftLeft", "shl"), ("shiftRight", "shr"),
        ("complement", "not"), ("decEq", "eq"), ("decLt", "lt"), ("decLe", "le"), ("toNat", "to_nat"),
        ("ofNat", "of_nat")] do
      out := out.push (ty ++ Name.mkSimple op, s!"uint{bits}_{p}")
    out := out.push (`Nat ++ Name.mkSimple s!"to{ty}", s!"uint{bits}_of_nat")
    out := out.push (Name.mkSimple s!"instDecidableEq{ty}", s!"uint{bits}_eq")
  return out.toList

/-- Casts along an equation (identities at run time), with the index of the
value argument they return. -/
def casts : List (Name × Nat) :=
  [(``Eq.ndrec, 1), (``Eq.rec, 1), (``Eq.ndrec_symm, 1), (``Eq.mpr, 0), (``Eq.mp, 0), (``cast, 0),
   (``id, 0), (``Decidable.decide, 0)]

/-- `UInt<a>.toUInt<b>`, `USize.toUInt<b>` and `UInt<a>.toUSize` as the two
widths (`USize` is 64 bits wide). -/
def uintConv? (n : Name) : Option (Nat × Nat) :=
  let ws := [(`UInt8, 8), (`UInt16, 16), (`UInt32, 32), (`UInt64, 64), (`USize, 64)]
  ws.findSome? fun (a, wa) => ws.findSome? fun (b, wb) =>
    if a != b && n == a.str s!"to{b}" then some (wa, wb) else none

def primOf? (n : Name) : Option String :=
  prims.lookup n <|> intPrims.lookup n <|> uintPrims.lookup n

/-! ### `Std.HashMap`

A `Std.HashMap` with a key of a builtin type is a native map (`ReadonlyMap`
in TS), whose keys compare by value. Its `BEq`/`Hashable` instance arguments
are dropped. Operations whose result depends on the order of the entries
(`toList`, `fold`, `keys`, iteration) are rejected: that order comes from
Lean's bucket layout and hash functions, which the generated code does not
reproduce. -/

/-- Key types of a native map. -/
def mapKeyTypes : List Name := [``Nat, ``Int, ``String, ``Char, ``Bool, ``UInt8, ``UInt16, ``UInt32, ``UInt64]

/-- Can values of `k` be keys of a native map? The builtin key types, and
pairs, structures and enums built from them: every target compares those by
value (TS through `rt.ValueMap`, Rust through derived `Ord`). The map's
`BEq` must then be structural equality, as `deriving BEq` gives (and `Hashable`
is not used). -/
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
            -- an enum constructor, or the one constructor of a structure
            cv.numFields == 0 || (iv.ctors.length == 1 &&
              (fieldTypes cv.type).all (isValueKey env · fuel))
          | _ => false
      -- an abbreviation (`abbrev ReplicaId := Nat`)
      | some (.defnInfo dv) => k.getAppArgs.isEmpty && isValueKey env dv.value fuel
      | _ => false
where
  fieldTypes : Expr → List Expr
    | .forallE _ d b _ => if b.hasLooseBVars then [mkConst `«dependent»] else d :: fieldTypes b
    | _ => []

/-- `Std.HashMap` operations with a native primitive. -/
def mapPrims : List (Name × String) := [
  (``Std.HashMap.insert, "map_insert"), (``Std.HashMap.get?, "map_get"),
  (``Std.HashMap.getD, "map_get_d"), (``Std.HashMap.contains, "map_contains"),
  (``Std.HashMap.erase, "map_erase"), (``Std.HashMap.size, "map_size"),
  (``Std.HashMap.isEmpty, "map_is_empty"), (``Std.HashMap.insertIfNew, "map_insert_if_new"),
  (``Std.HashMap.alter, "map_alter"), (``Std.HashMap.modify, "map_modify"),
  -- order-independent bulk operations (`∪` keeps `m₂`'s value, `∩` and `\`
  -- keep `m₁`'s entries; `ofList`/`insertMany` keep the last value)
  (``Std.HashMap.union, "map_union"), (``Std.HashMap.inter, "map_inter"),
  (``Std.HashMap.diff, "map_diff"), (``Std.HashMap.filter, "map_filter"),
  (``Std.HashMap.all, "map_all"), (``Std.HashMap.any, "map_any"),
  (``Std.HashMap.ofList, "map_of_list"), (``Std.HashMap.ofArray, "map_of_list"),
  (``Std.HashMap.insertMany, "map_insert_many"),
  -- what the `GetElem?` and `Membership` instances (`m[k]?`, `m[k]`, `k ∈ m`)
  -- inline to; their map argument is the map itself, seen through
  -- `HashMap.inner`, `DHashMap.inner` and a `Subtype`
  (``Std.DHashMap.Internal.Raw₀.Const.get?, "map_get"),
  (``Std.DHashMap.Internal.Raw₀.Const.get, "map_get_present"),
  (``Std.DHashMap.Internal.Raw₀.Const.getD, "map_get_d"),
  (``Std.DHashMap.Internal.Raw₀.contains, "map_contains"),
  -- what `HashSet.insert`/`erase` and `HashMap.insert` inline to in a do-block
  (``Std.DHashMap.Internal.Raw₀.insertIfNew, "map_insert_if_new"),
  (``Std.DHashMap.Internal.Raw₀.insert, "map_insert"), (``Std.DHashMap.Internal.Raw₀.erase, "map_erase")]

/-- `Std.HashSet α` is a map from `α` to `Unit` (`Ty.map α .unit`): its
operations that do not depend on the order of the elements map onto the map
primitives, `(set operation, map primitive, takes an element to insert)`. -/
def setPrims : List (Name × String × Bool) := [
  (``Std.HashSet.insert, "map_insert", true), (``Std.HashSet.contains, "map_contains", false),
  (``Std.HashSet.erase, "map_erase", false), (``Std.HashSet.size, "map_size", false),
  (``Std.HashSet.isEmpty, "map_is_empty", false),
  (``Std.HashSet.emptyWithCapacity, "map_empty", false),
  (``Std.HashSet.union, "map_union", false), (``Std.HashSet.inter, "map_inter", false),
  (``Std.HashSet.diff, "map_diff", false), (``Std.HashSet.filter, "set_filter", false),
  (``Std.HashSet.all, "set_all", false), (``Std.HashSet.any, "set_any", false),
  (``Std.HashSet.beq, "set_eq", false), (``Std.HashSet.ofList, "set_of_list", false),
  (``Std.HashSet.ofArray, "set_of_list", false), (``Std.HashSet.insertMany, "set_insert_many", false)]

/-- Bulk insertions whose collection argument may be an `Array` (`ofArray`,
`insertMany` at `ρ := Array _`): the primitives take a list, so the array
is converted (a no-op in the targets where both are the same). -/
def arrayArgOps : List String := ["map_of_list", "map_insert_many", "set_of_list", "set_insert_many"]

/-- The collection type of an `insertMany` call, when it is neither a `List`
nor an `Array` (inserting from another table depends on its order). -/
def badCollection? (n : Name) (args : Array (Arg .pure)) : Option Expr :=
  let rho := if n == ``Std.HashSet.insertMany then args[3]?
    else if n == ``Std.HashMap.insertMany then args[4]? else none
  match rho with
  | some (Arg.type t _) => if t.isAppOf ``List || t.isAppOf ``Array then none else some t
  | _ => none

/-- `xs` as a list when the call has an `Array` collection argument. -/
def listOfCollection (n : Name) (args : Array (Arg .pure)) (vs : List IR.Expr) : List IR.Expr :=
  -- `ρ` of `HashSet.insertMany α _ _ ρ` and `HashMap.insertMany α β _ _ ρ`
  let rho := if n == ``Std.HashSet.insertMany then args[3]?
    else if n == ``Std.HashMap.insertMany then args[4]? else none
  let isArray := n == ``Std.HashMap.ofArray || n == ``Std.HashSet.ofArray ||
    (match rho with | some (Arg.type t _) => t.isAppOf ``Array | _ => false)
  if isArray then
    match vs.reverse with
    | xs :: rest => (IR.Expr.prim "array_to_list" [xs] :: rest).reverse
    | [] => vs
  else vs

/-- `Std.HashSet` operations rejected because their result depends on the
order of the elements. -/
def setOrdered : List Name := [``Std.HashSet.toList, ``Std.HashSet.toArray, ``Std.HashSet.fold,
  ``Std.HashSet.foldM, ``Std.HashSet.forM, ``Std.HashSet.forIn, ``Std.HashSet.partition]

/-- `Std.HashMap` operations rejected because their result depends on the
order of the entries. -/
def mapOrdered : List Name := [``Std.HashMap.toList, ``Std.HashMap.toArray, ``Std.HashMap.fold,
  ``Std.HashMap.foldM, ``Std.HashMap.keys, ``Std.HashMap.keysArray, ``Std.HashMap.values,
  ``Std.HashMap.valuesArray, ``Std.HashMap.forM, ``Std.HashMap.forIn, ``Std.HashMap.partition]

/-- Iteration over a table in Lean's order, as primitives that list the
entries in the host's order. Allowed only where the order cannot matter:
see `orderFreeLets`. -/
def iterOps : List (Name × String) := [
  (``Std.HashSet.toList, "map_keys"), (``Std.HashMap.keys, "map_keys"),
  (``Std.HashMap.toList, "map_to_list"), (``Std.HashMap.values, "map_values")]

/-- List functions whose result, taken as a multiset, does not depend on the
order of the input list's elements, with the position of that list among
their arguments (type arguments included). -/
def orderBlindMaps : List (Name × Nat) := [(``List.map, 3), (``List.mapTR, 3), (``List.filter, 2),
  (``List.filterTR, 2), (``List.filterMap, 3), (``List.filterMapTR, 3)]

/-- Consumers whose result does not depend on the order of the list at the
given argument position (type arguments included). Only that position: the
element of `List.contains`/`elem` is compared with `==`, which for a list
depends on its order (`xss.contains s.toList`). -/
def orderBlindSinks : List (Name × Nat) := [(``Std.HashSet.ofList, 3), (``Std.HashSet.insertMany, 6),
  (``List.length, 1), (``List.lengthTR, 1), (``List.any, 1), (``List.all, 1), (``List.contains, 2), (``List.elem, 3),
  (``List.isEmpty, 1)]

/-- The `let`s of `iterOps` in `code` whose result only flows, through the
list argument of `orderBlindMaps`, into the list argument of
`orderBlindSinks` (as data, not as a function): those can list the entries in
any order. `HashSet.ofList (s.toList.map f)` is allowed; `s.toList`
returned, matched on, folded or compared (`xss.contains s.toList`) is not. -/
partial def orderFreeLets (code : Code .pure) : Std.HashSet FVarId := Id.run do
  -- every `let x := c args`, and every variable used other than as an argument of one
  let mut lets : Array (FVarId × Name × Array (Option FVarId)) := #[]
  let mut other : Std.HashSet FVarId := {}
  let mut todo : List (Code .pure) := [code]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail
    match c with
    | .let decl k =>
      match decl.value with
      | .const n _ args _ =>
        lets := lets.push (decl.fvarId, n, args.map fun | .fvar x => some x | _ => none)
      | .fvar f args =>
        other := (args.filterMap fun | .fvar x => some x | _ => none).foldl (·.insert ·) (other.insert f)
      | .proj _ _ x _ => other := other.insert x
      | _ => pure ()
      todo := k :: todo
    | .fun decl k | .jp decl k => todo := decl.value :: k :: todo
    | .jmp _ args => other := (args.filterMap fun | .fvar x => some x | _ => none).foldl (·.insert ·) other
    | .cases cs =>
      other := other.insert cs.discr
      todo := cs.alts.toList.map (·.getCode) ++ todo
    | .return x => other := other.insert x
    | _ => pure ()
  -- the roots, and the variables derived from each through `orderBlindMaps`
  let mut root : Std.HashMap FVarId FVarId := {}
  for (x, n, _) in lets do
    if (iterOps.lookup n).isSome then root := root.insert x x
  let mut changed := true
  while changed do
    changed := false
    for (x, n, args) in lets do
      if let some i := orderBlindMaps.lookup n then
        if !root.contains x then
          if let some r := (args[i]?.join).bind (root[·]?) then
            root := root.insert x r
            changed := true
  -- a root fails when anything derived from it is used another way
  let mut bad : Std.HashSet FVarId := {}
  for (x, r) in root.toList do
    if other.contains x then bad := bad.insert r
  for (_, n, args) in lets do
    let ok := (orderBlindMaps.lookup n).orElse fun _ => orderBlindSinks.lookup n
    for a in args, i in [0:args.size] do
      if let some r := a.bind (root[·]?) then
        unless ok == some i do bad := bad.insert r
  return root.fold (init := {}) fun acc x r => if x == r && !bad.contains r then acc.insert x else acc

/-- Types that only exist inside Lean's hash table implementation. A `let` of
one of them feeds `Std.HashMap.mk`, which only appears where `{}` (or
`emptyWithCapacity`) was inlined: the whole construction is the empty map. -/
def isHashMapInternal (ty : Expr) : Bool :=
  (ty.find? fun e => match e.constName? with
    | some n => (`Std.DHashMap).isPrefixOf n
    | none => false).isSome

/-- A `Std.HashMap`/`HashSet` operation or hash table internal: all of them
drop their instance arguments, or are rejected with an error naming them. -/
def isHashOp (n : Name) : Bool :=
  (`Std.HashMap).isPrefixOf n || (`Std.HashSet).isPrefixOf n || (`Std.DHashMap).isPrefixOf n

/-- The key and value types of a hash table internal type (`DHashMap.Raw α
fun _ => β`, a `Subtype` of one). -/
partial def internalMapArgs? (ty : Expr) : Option (Expr × Expr) := do
  let as := ty.getAppArgs
  let n ← ty.getAppFn.constName?
  if n == ``Subtype then return ← internalMapArgs? (← as[0]?)
  guard ((`Std.DHashMap).isPrefixOf n && as.size ≥ 2)
  match as[1]! with
  | .lam _ _ b _ => if b.hasLooseBVars then none else some (as[0]!, b)
  | _ => none

/-- Library functions with a type class argument that map to a primitive when
instantiated at one of the given builtin types. Their instance arguments are
dropped. -/
def typedPrims : List (Name × List Name × String) := [
  (``List.sum, [``Nat, ``Int], "list_sum"),
  (``List.contains, [``Nat, ``Int, ``String, ``Char, ``Bool], "list_contains"),
  (``Array.contains, [``Nat, ``Int, ``String, ``Char, ``Bool], "list_contains"),
  (``List.elem, [``Nat, ``Int, ``String, ``Char, ``Bool], "list_elem")
] ++ mapPrims.map fun (n, op) => (n, [], op)  -- `[]`: any value key (`isValueKey`)

/-- The typed primitive for `n` applied to `args`, if any. -/
def typedPrimOf? (env : Environment) (n : Name) (args : Array (Arg .pure)) : Option String := do
  let (_, tys, op) ← typedPrims.find? (·.1 == n)
  let .type t _ ← args[0]? | none
  if tys.isEmpty then return ← if isValueKey env t then some op else none
  let some c := t.constName? | none
  if tys.contains c then some op else none

/-- Primitives with a `_boxed` variant, for when their type wraps a nullable
type argument in `Option` (IR.lean, "Nested `Option`"). `Option.map` has
`option_map_boxed_in`/`_out`/`_both` instead. -/
def boxedPrims : List String :=
  ["list_find", "list_head", "list_last", "option_get_d", "list_filter_map", "map_get", "map_alter"]

/-- Primitives that only compare an `Option` with `none`, which is `null` boxed
or not. -/
def boxAgnosticPrims : List String := ["option_is_some", "option_is_none"]

/-- The binders (0 = outermost) that `e` wraps in `Option` directly
(`Option α`). `depth` counts the binders above `e`. -/
partial def optionBVars (e : Expr) (depth : Nat := 0) (acc : List Nat := []) : List Nat :=
  match e with
  | .app (.const ``Option _) (.bvar k) => if k < depth then (depth - 1 - k) :: acc else acc
  | .app f a => optionBVars a depth (optionBVars f depth acc)
  | .forallE _ d b _ | .lam _ d b _ => optionBVars b (depth + 1) (optionBVars d depth acc)
  | .mdata _ e => optionBVars e depth acc
  | _ => acc

/-- Effectful types, rejected in exported code (§3.6). -/
def effectTypes : List Name :=
  [``IO.RealWorld, ``EStateM, ``EIO, ``BaseIO, ``ST, ``Task, ``IO.Ref, ``ST.Ref]

/-- Runtime-internal types that only Lean's own fast paths use. -/
def internalTypes : List Name := [``FloatArray, ``Thunk]

end Leanto.Lower
