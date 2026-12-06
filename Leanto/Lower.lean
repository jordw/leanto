import Lean
import Leanto.Attr
import Leanto.IR
import Leanto.Unrecurse
import Leanto.Machine
import Leanto.Bounded
import Leanto.Impl
import Leanto.Lcnf
import Leanto.Json

/-!
# LCNF → Core IR

Lowers the `early` LCNF of `Leanto.Lcnf` (docs/design.md §3.1, docs/findings.md) to `Leanto.IR`.
Starting from the `@[leanto]` declarations, it follows calls into other user
functions and the types they mention, so the result is closed apart from the
runtime primitives in `prims`.

Anything outside the supported subset is an error located at the declaration
that contains it (`LowerError`). All errors are collected, not just the first.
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

/-! ## Errors -/

structure LowerError where
  decl : Name
  msg : String
  loc : Option SourceLoc
  /-- For an error inside a library function: the calls that led to it,
  nearest first, ending at a user declaration. -/
  via : List Name := []

/-- The message without its location: what `@[leanto]` reports in the editor. -/
def LowerError.body (e : LowerError) : String :=
  let via := if e.via.isEmpty then "" else
    s!", needed by {" ← ".intercalate (e.via.map (s!"`{·}`"))}"
  s!"{e.msg}\n  in `{e.decl}`{via}"

def LowerError.render (e : LowerError) : String :=
  let where_ := match e.loc with
    | some l => s!"{l.file}:{l.line}:{l.col}: "
    | none => ""
  s!"{where_}error: {e.body}"

/-- For a compiler specialisation `f._at_.g.spec_N` (a decl that exists only
in the stored LCNF), the function `g` it was made for. -/
def specTarget? (n : Name) : Option Name := do
  let cs := n.components
  -- an instance at nullable type arguments, `f._boxed.<types>` (`instName`)
  if let some i := cs.findIdx? (· == `_boxed) then
    guard (i > 0)
    return (cs.take i).foldl (· ++ ·) .anonymous
  let i ← cs.findIdx? (· == `_at_)
  let rest := (cs.drop (i + 1)).dropLast
  guard !rest.isEmpty
  return rest.foldl (· ++ ·) .anonymous

/-- For a compiler specialisation `f._at_.g.spec_N`, the function `f`. -/
def specBase? (n : Name) : Option Name := do
  let cs := n.components
  let i ← cs.findIdx? (· == `_at_)
  guard (i > 0)
  return (cs.take i).foldl (· ++ ·) .anonymous

/-- The source file and position of `n`, if known. -/
partial def sourceLoc? (n : Name) : CoreM (Option SourceLoc) := do
  let env ← getEnv
  if let some g := specTarget? n then return ← sourceLoc? g
  let some ranges ← findDeclarationRanges? n | return none
  let some idx := env.getModuleIdxFor? n | return none
  let mod := env.header.moduleNames[idx.toNat]!
  let file := mod.components.foldl (fun acc c => if acc.isEmpty then c.toString else acc ++ "/" ++ c.toString) ""
  return some { file := file ++ ".lean", line := ranges.range.pos.line, col := ranges.range.pos.column + 1 }

/-! ## State -/

/-- What leanto knows about a user inductive type. -/
structure TypeInfo where
  decl : TypeDecl
  numParams : Nat
  /-- Per constructor (full name): its fields, `none` for a proof field. -/
  ctors : List (Name × List (Option String))
  isStruct : Bool
  isEnum : Bool
  /-- What decoders check beyond the fields' types (`ctorChecks`). -/
  invariants : List Invariant := []
  deriving Inhabited

/-- Why the kernel definition of a constant cannot be trusted to mean what
the lowered code computes (docs/design.md §3.6): each a chain of constants,
from one it uses to the culprit. -/
structure Taint where
  /-- It depends on `sorryAx` (a `sorry`, in a value or in a proof). -/
  sorry? : Option (List Name) := none
  /-- Its code reaches a user declaration with `@[implemented_by]`. -/
  impl? : Option (List Name) := none
  /-- Its code reaches a function that a user `@[csimp]` lemma with
  `sorryAx` or a non-standard axiom replaces (the lemma last). -/
  csimp? : Option (List Name) := none
  deriving Inhabited

structure State where
  types : Std.HashMap Name TypeInfo := {}
  typeOrder : Array Name := #[]
  fnQueue : Array Name := #[]
  fnSeen : NameSet := {}
  /-- The first function that called each queued one (for error chains). -/
  usedBy : NameMap Name := {}
  fns : Array FnDecl := #[]
  errors : Array LowerError := #[]
  /-- Functions not to lower (already checked elsewhere: `Leanto.Check`). -/
  skip : Name → Bool := fun _ => false
  /-- Instances of generic functions at nullable type arguments (`instName`):
  the function and, per argument position, the type it is lowered at. -/
  insts : NameMap (Name × Array (Option Expr)) := {}
  instNames : Std.HashMap (Name × Array (Option Expr)) Name := {}
  /-- Per instance: the type parameters of its callers that its types mention
  (loose bound variables in its `insts` key), by their Lean names. They are
  type parameters of the instance, after the function's own. -/
  instVars : NameMap (Array Name) := {}
  /-- Instances of generic types at nullable type arguments, by the type and
  its type arguments (`none`: still a parameter). -/
  tyInstNames : Std.HashMap String Name := {}
  /-- Each function without loops (self tail calls kept as calls, no
  `Unrecurse`), with the types of its locals: what Leanto/Machine.lean
  rewrites. -/
  plain : Std.HashMap Name (List Stmt × Std.HashMap String Ty) := {}
  /-- `taintOf`'s answers, by constant. -/
  taint : Std.HashMap Name Taint := {}
  /-- `badCSimps`, once computed. -/
  badCSimp : Option (NameMap Name) := none

abbrev M := StateRefT State CoreM

/-! ## Names -/

/-- Greek letters (usual for type parameters) to Latin ones. -/
def greek : List (Char × Char) :=
  [('α', 'a'), ('β', 'b'), ('γ', 'c'), ('δ', 'd'), ('ε', 'e'), ('σ', 's'), ('τ', 't'),
   ('ι', 'i'), ('κ', 'k'), ('μ', 'm'), ('ν', 'n'), ('ρ', 'r'), ('ω', 'w')]

/-- A readable local name from an LCNF binder (`head.13` → `head`, `_x.35` → `x`). -/
def localBase (n : Name) : String :=
  let n := n.eraseMacroScopes
  let n := match n with | .num p _ => p | n => n
  let s := match n with | .str _ s => s | _ => "x"
  let cs := s.toList.dropWhile (· == '_')
  let cs := cs.map fun c => match greek.lookup c with
    | some l => l
    | none => if c.isAlphanum then c else '_'
  -- never a leading `_` either (`η` would be `_`): the backends mark an
  -- unused parameter with one, and `_` + `_` is `__`, the name of `ηη`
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

def isUserModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx =>
    let root := env.header.moduleNames[idx.toNat]!.getRoot
    !(root == `Init || root == `Std || root == `Lean || root == `Lake)

/-- Is `inst : BEq k` (`k` a key accepted by `isValueKey`) equality by
value, which is how every generated map compares keys? If not, the instance
to blame. A hand-written `BEq` that ignores a field (`a.major == b.major &&
…` without `build`) would make Lean and the generated code disagree on which
keys are the same.

* `instBEqOfDecidableEq` (from `deriving DecidableEq`): it decides `=`.
* A builtin key type (`Nat`, `String`, …): its library instance.
* `Prod`: `instBEqProd`, with each component's instance checked.
* A structure: `x == y` must be definitionally the field-wise comparison
  `a₁ == b₁ && (a₂ == b₂ && …)` that `deriving BEq` builds, for symbolic
  fields (so the check is sound: it holds for all values), with each field's
  instance checked in turn.
* An enum: `cᵢ == cⱼ` must reduce to `i = j` for every pair of constructors.

Only `BEq` matters: `Hashable` only places keys in buckets, which changes
the order of the entries (already rejected wherever it could be observed,
see `orderFreeLets`), never which keys are equal. -/
partial def nonValueBEq? (k inst : Expr) (fuel : Nat := 8) : MetaM (Option Expr) := do
  let inst ← instantiateMVars inst
  let env ← getEnv
  let fuel' ← match fuel with | 0 => return some inst | f + 1 => pure f
  let some c := inst.getAppFn.constName? |
    -- a piece of a call's instance that is not a closed term (a projection
    -- out of `String`'s order package): check the type's own instance
    if inst.hasFVar && !k.hasFVar then
      nonValueBEq? k (← Meta.synthInstance (← Meta.mkAppM ``BEq #[k])) fuel'
    else return some inst
  if c == ``instBEqOfDecidableEq then return none
  let some kn := k.getAppFn.constName? | return some inst
  if mapKeyTypes.contains kn then
    -- (`BEq.mk f`: a hand-written instance, passed explicitly)
    return if isUserModule env c || c == ``BEq.mk then some inst else none
  if kn == ``Prod then
    let #[a, b] := k.getAppArgs | return some inst
    let #[_, _, ia, ib] := inst.getAppArgs | return some inst
    unless c == ``instBEqProd do return some inst
    if let some bad ← nonValueBEq? a ia fuel' then return some bad
    return ← nonValueBEq? b ib fuel'
  match env.find? kn with
  | some (.defnInfo dv) =>
    -- an abbreviation of a key type: the instance is the unfolded type's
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

/-- The error for a map or set keyed by `k` whose `BEq` instance `inst` is not
equality by value, if it is not. -/
def keyBEqError? (what : String) (k : Expr) (inst? : Option Expr := none) : MetaM (Option MessageData) := do
  let inst ← match inst? with
    | some i => pure i
    | none =>
      try Meta.synthInstance (← Meta.mkAppM ``BEq #[k])
      catch _ => return none  -- no instance: nothing to compare with
  let some bad ← nonValueBEq? k inst | return none
  let bad := if bad.getAppFn.isConst && !bad.isAppOf ``BEq.mk then m!"`{bad}`"
    else m!"(a hand-written `BEq.mk …`)"
  return some m!"{what} with keys of type `{k}` is not supported: its `BEq` instance {bad} is not equality by value (generated maps and sets compare keys field by field, like `deriving BEq` or `deriving DecidableEq`). Derive the instance, or key the map by a value that keeps only the fields that matter"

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

/-! ## Functions -/

structure FnCtx where
  self : Name
  /-- Value parameters of `self`, for self tail calls. -/
  selfParams : List String
  inLambda : Bool := false
  /-- Keep self tail calls as calls (a lambda captures a parameter). -/
  noLoop : Bool := false

structure FnState where
  names : Std.HashMap FVarId String := {}
  tys : Std.HashMap FVarId Ty := {}
  used : Std.HashSet String := {}
  erased : Std.HashSet FVarId := {}
  tyVars : Std.HashMap FVarId String := {}
  /-- Enclosing join points, innermost first. -/
  jps : List FVarId := []
  jpParams : Std.HashMap FVarId (List String) := {}
  /-- Join points lowered as local functions, by name. -/
  jpFns : Std.HashMap FVarId String := {}
  /-- Locals named after compiler temporaries (candidates for inlining). -/
  temps : Std.HashSet String := {}
  loops : Bool := false
  /-- Lets of the literal `0`, of `String.Pos.Raw.mk 0` and of `[]`: the
  arguments of the `String.splitOnAux s sep 0 0 0 []` that `splitOn`
  inlines to in a do-block's stored LCNF. -/
  zeros : Std.HashSet FVarId := {}
  /-- `let`s of `iterOps` whose order cannot matter (`orderFreeLets`). -/
  orderFree : Std.HashSet FVarId := {}
  zeroPos : Std.HashSet FVarId := {}
  /-- Lets of a slice's bounds in its string (`sl.startInclusive`,
  `sl.endExclusive`, their offsets): the slice and whether it is the end.
  Lean inlines `sl.utf8ByteSize` to the difference of the two, which is
  the size of its contents; anything else that reads them is rejected. -/
  sliceBounds : Std.HashMap FVarId (FVarId × Bool) := {}
  nils : Std.HashSet FVarId := {}
  /-- Lets of a natural-number literal. -/
  natLits : Std.HashMap FVarId Nat := {}
  /-- Lets of the constructor index of a value of an enum-like inductive
  (`T.ctorIdx a`, or `getObjTagNat a` where Lean inlined it): the type and
  the value. A derived `DecidableEq`/`BEq` compares two of these, or one and
  a literal, which `enumEq?` turns into the host's own `==`. -/
  enumIdx : Std.HashMap FVarId (Name × FVarId) := {}
  /-- In an instance at nullable type arguments (`instName`): its type
  parameters and the types they stand for. -/
  tySubst : Std.HashMap FVarId Expr := {}
  /-- The Lean names of type parameters (for messages). -/
  tyVarNames : Std.HashMap FVarId Name := {}
  /-- The values of the `let`s of `BEq` instances (`beqLets`). -/
  beqVals : Std.HashMap FVarId Expr := {}
  /-- The `USize`s that are a `for` loop's array index or size, `Nat`s
  (`loopIndexVars`); every other `USize` is a `UInt64`. -/
  natIdx : Std.HashSet FVarId := {}
  /-- Lets of a `USize` literal: a `Nat` literal where a loop index is
  wanted (`loopIndexArgs`), a `UInt64` elsewhere. Lean shares one literal
  between the two (`0` as the index and as a `USize` loop state). -/
  usizeLits : Std.HashMap FVarId Nat := {}
  /-- Lets of `xs.usize`, with `xs`: likewise shared (`loopIndexVars`). -/
  usizeArrs : Std.HashMap FVarId FVarId := {}

abbrev FnM := ReaderT FnCtx (StateRefT FnState M)

/-- Does `k` jump to join point `t` from inside the continuation of a join
point nested in it? Falling through to `t` would then run the nested one's
body first, so `t` must become a local function. -/
partial def jumpsPast (t : FVarId) (inner : Bool) : Code .pure → Bool
  | .let _ k | .fun _ k _ => jumpsPast t inner k
  -- a jump from the body of a join point that itself becomes a local
  -- function cannot fall through to `t` either
  | .jp d k => jumpsPast t (inner || jumpsPast d.fvarId false k) d.value || jumpsPast t true k
  | .jmp f _ => f == t && inner
  | .cases cs => cs.alts.any (jumpsPast t inner ·.getCode)
  | _ => false

def fresh (binder : Name) : FnM String := do
  let base := localBase binder
  let used := (← get).used
  let mut n := base
  let mut k := 2
  while used.contains n || Leanto.IR.reserved.contains n do
    n := s!"{base}{k}"
    k := k + 1
  modify fun s => { s with used := s.used.insert n }
  return n

def bind (id : FVarId) (binder : Name) (ty : Ty) : FnM String := do
  let n ← fresh binder
  modify fun s => { s with names := s.names.insert id n, tys := s.tys.insert id ty,
                           temps := if isTempBinder binder then s.temps.insert n else s.temps }
  return n

def slicePositionsError : MessageData :=
  m!"a `String.Slice`'s underlying string and its bounds in that string (`str`, `startInclusive`, `endExclusive`, `Slice.Pos.str`) are not supported: leanto represents a slice by its contents. Positions within the slice (`startPos`, `endPos`, `find?`, `Pos.get`, …) work, and `copy` gives the contents"

def varOf (id : FVarId) : FnM IR.Expr := do
  match (← get).names[id]? with
  | some n => return .var n
  | none =>
    if (← get).zeroPos.contains id then return .lit (.nat 0)
    if (← get).sliceBounds.contains id then throwError slicePositionsError
    throwError "internal: unbound variable"

/-- The generated name of a bound variable. -/
def nameOf (id : FVarId) : FnM String := do
  match (← get).names[id]? with
  | some n => return n
  | none =>
    if (← get).sliceBounds.contains id then throwError slicePositionsError
    throwError "internal: unbound variable"

def tyOf (id : FVarId) : FnM Ty := do
  match (← get).tys[id]? with
  | some t => return t
  | none => throwError "internal: untyped variable"

/-- `e` with the type parameters of an instance replaced by their types. -/
def substTy (e : Expr) : FnM Expr := do
  let sub := (← get).tySubst
  if sub.isEmpty then return e
  return e.replace fun | .fvar id => sub[id]? | _ => none

def ty (e : Expr) : FnM Ty := do
  lowerTy (← get).tyVars [] (← substTy e)

/-- The type of variable `id` of type `e`: a `for` loop's index is a `Nat`
(`FnState.natIdx`). -/
def varTy (id : FVarId) (e : Expr) : FnM Ty := do
  if (← get).natIdx.contains id then return .nat
  ty e

/-- Whether type argument `t` is nullable in TypeScript, Ruby and Python
(`Ty.nullable`): an `Option` of it boxes its value. -/
def nullableArg (t : Expr) : FnM Bool := do
  try return (← ty t).nullable catch _ => return false

/-- Primitive `op` for `n` applied to `args`, with a `_boxed` mark when the
type of `n` wraps a nullable type argument in `Option` (IR.lean, "Nested
`Option`"). -/
def boxedOp (n : Name) (args : Array (Arg .pure)) (op : String) : FnM String := do
  let some ci := (← getEnv).find? n | return op
  let mut boxed := #[]
  for i in (optionBVars ci.type).eraseDups do
    if let some (.type t _) := args[i]? then
      if ← nullableArg t then boxed := boxed.push (i, t)
  let some (_, t) := boxed[0]? | return op
  if boxAgnosticPrims.contains op then return op
  if op == "option_map" then
    let side := match boxed.any (·.1 == 0), boxed.any (·.1 == 1) with
      | true, true => "both" | true, false => "in" | _, _ => "out"
    return s!"option_map_boxed_{side}"
  if boxedPrims.contains op then return op ++ "_boxed"
  throwError "`{n}` with type argument `{t}` is not supported yet: its result would nest `Option`s"

/-- A short name for a type (`Option (Option Nat)` → `OptionOptionNat`). -/
partial def tyTag : Expr → String
  | .const ``PUnit _ => "Unit"
  | .const (.str _ s) _ => String.ofList (s.toList.filter Char.isAlphanum)
  | .app f a => tyTag f ++ tyTag a
  | .mdata _ e => tyTag e
  | _ => "T"

/-- How many `Option`s `t` nests at its head. -/
partial def optionDepth (t : Expr) : Nat :=
  match t.consumeMData with
  | .app (.const ``Option _) a => optionDepth a + 1
  | _ => 0

/-- The deepest `Option` nesting a copy is made at (`instCall?`). -/
def maxShapeDepth : Nat := 8

/-- The shape of nullable type `t`, which is all an instance at `t` depends
on (`instCall?`): its `Option`s down to a non-nullable type, which becomes a
hole (a fresh variable, pushed to `holes`): `Option (Option Nat)` →
`Option (Option T)`. `Unit`, or an alias of a nullable type, stays. -/
partial def nullableShape (t : Expr) (holes : Array FVarId) : FnM (Expr × Array FVarId) := do
  match t.consumeMData with
  | .app (.const ``Option us) a =>
    if ← nullableArg a then
      let (a', holes) ← nullableShape a holes
      return (.app (.const ``Option us) a', holes)
    let id ← mkFreshFVarId
    return (.app (.const ``Option us) (.fvar id), holes.push id)
  | _ => return (t, holes)

/-- The instance of generic function `n` that a call with `args` needs, when
a type argument is nullable (an `Option`, `Unit`): generic code does not box
an `Option` of its type parameter, so the call goes to a copy of `n` lowered
at the type's shape (`nullableShape`: `n._boxed.OptionT` for `Option Nat`
and for `Option β`), where such an `Option` boxes like any other nested one
(IR.lean, "Nested `Option`"). The other type arguments, and the shape's
holes, are type parameters of the copy. This is sound because generic code
only ever runs at non-nullable type arguments, every call at a nullable one
going to a copy: so a hole is never `null`, and in generic code over `β`,
`Option β` is `β | null` and an `Option` of it boxes. -/
def instCall? (n : Name) (args : Array (Arg .pure)) : FnM (Option Name) := do
  let mut key : Array (Option Expr) := #[]
  let mut any := false
  let mut holes : Array FVarId := #[]
  for a in args do
    let t? ← match a with
      | .type t _ => pure (some (← substTy t))
      | .fvar id => pure (← get).tySubst[id]?
      | _ => pure none
    match t? with
    | some t =>
      if ← nullableArg t then
        any := true
        let (sh, hs) ← nullableShape t holes
        holes := hs
        key := key.push (some sh)
      else key := key.push none
    | none => key := key.push none
  unless any do return none
  -- trailing positions without a type: not part of the key
  while key.back? == some none do key := key.pop
  -- polymorphic recursion (`f n (some a)` inside `f`) would need a copy at
  -- every depth
  if key.any (·.any (optionDepth · > maxShapeDepth)) then
    throwError "calling `{n}` with a type argument nesting more than {maxShapeDepth} `Option`s is not supported: in TypeScript, Ruby and Python each depth of nested `Option` needs its own copy of `{n}`, and a function that calls itself at a deeper `Option` (polymorphic recursion) would need one for every depth"
  -- The holes, and any type parameters of the caller left in the key (an
  -- alias of an `Option`), are type parameters of the copy, after its own:
  -- the key has them as loose bound variables, in order of first occurrence,
  -- so one copy serves every type of that shape.
  let fvs := key.foldl (fun acc t? => match t? with | some t => fvarsInOrder t acc | none => acc) #[]
  let st ← get
  let mut names := #[]
  for id in fvs do
    if holes.contains id then names := names.push `t
    else if st.tyVars.contains id then names := names.push (st.tyVarNames[id]?.getD `α)
    else throwError "calling `{n}` at a type that depends on a local value is not supported"
  -- universe levels are erased (`Option.{u_1} β` and `Option.{u_2} β` share)
  let eraseLevels (e : Expr) : Expr := e.replace fun
    | .const c us => some (.const c (us.map fun _ => Level.zero))
    | .sort _ => some (.sort Level.zero)
    | _ => none
  key := key.map (·.map fun t => eraseLevels (t.abstract (fvs.map Expr.fvar)))
  if let some m := (← getThe State).instNames[(n, key)]? then return some m
  -- (`lastOf._boxed.OptionT`)
  let named := names.map fun nm => Expr.const (Name.mkSimple (localBase nm).capitalize) []
  let tag := String.join (key.toList.filterMap (·.map fun t => tyTag (t.instantiateRev named)))
  let mut m := (n.str "_boxed").str tag
  let mut i := 2
  while (← getThe State).insts.contains m do
    m := (n.str "_boxed").str s!"{tag}{i}"
    i := i + 1
  modifyThe State fun s => { s with insts := s.insts.insert m (n, key),
                                    instNames := s.instNames.insert (n, key) m,
                                    instVars := s.instVars.insert m names }
  return some m

/-- Value arguments: drop type arguments, erased arguments and erased variables. -/
def valueArgs (args : Array (Arg .pure)) : FnM (List IR.Expr) := do
  let mut out := #[]
  for a in args do
    match a with
    | .fvar id =>
      -- a type parameter passed on (`f α x` in a specialisation over `Type u`)
      -- is a type argument, not a value
      let st ← get
      unless st.erased.contains id || st.tyVars.contains id do out := out.push (← varOf id)
    | _ => pure ()
  return out.toList

/-- The hypotheses of `n`'s declared type and its parameters of a refined
type (`Fin n`, a subtype), pretty-printed: what a signature without proofs
no longer says (audit/rs R13). -/
def erasedRequirements (n : Name) : CoreM (List String) := do
  let some ci := (← getEnv).find? n | return []
  try
    Meta.MetaM.run' do
      Meta.forallTelescope ci.type fun xs _ => do
        let mut out := #[]
        for x in xs do
          let d ← x.fvarId!.getDecl
          if d.binderInfo.isInstImplicit then continue
          let t ← instantiateMVars d.type
          let refined := t.isAppOf ``Fin || t.isAppOf ``Subtype
          if (← Meta.isProp t) || refined then
            out := out.push s!"{d.userName.eraseMacroScopes} : {← Meta.ppExpr t}"
        return out.toList
  catch _ => return []

/-- Classify parameters into type parameters (bound as type variables), erased
ones and value parameters. -/
def lowerParams (ps : Array (Param .pure)) (key : Array (Option Expr) := #[]) :
    FnM (List String × List (String × Ty)) := do
  let mut tps := #[]
  let mut vps := #[]
  for (p, i) in ps.toList.zipIdx do
    if let some (some t) := key[i]? then
      -- an instance's type parameter: the type it stands for
      modify fun s => { s with tySubst := s.tySubst.insert p.fvarId t,
                               erased := s.erased.insert p.fvarId }
    else if p.type.isSort || (p.type.isForall && p.type.getForallBody.isSort) then
      let n ← fresh p.binderName
      modify fun s => { s with tyVars := s.tyVars.insert p.fvarId n,
                               tyVarNames := s.tyVarNames.insert p.fvarId p.binderName.eraseMacroScopes }
      tps := tps.push n
    else if p.type.isErased then
      modify fun s => { s with erased := s.erased.insert p.fvarId }
    else
      let t ← varTy p.fvarId p.type
      vps := vps.push (← bind p.fvarId p.binderName t, t)
  return (tps.toList, vps.toList)

/-- A string function taking a pattern (`String.dropWhile s pat`,
`String.Slice.contains s pat`, …): the operation's name in `Leanto.Impl`
and the positions of the string, the pattern and (for `replace`) the
replacement among its arguments. The pattern's type is argument 0. -/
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
      -- `{ρ σ} [Iterator] [IteratorLoop] s pat [ToForwardSearcher]`
      | "Contains" => (b, 4, 5, none)
      -- `… {α} [ToSlice α] s pat [ToForwardSearcher] r`
      | "Replace" => (b, 6, 7, some 9)
      -- `{ρ} s pat [ForwardPattern]`
      | _ => (b, 1, 2, none)
  | _ => none

/-- A string function without a pattern, on a `String` or a `String.Slice`
(a slice is its contents): its definition in `Leanto.Impl`, or `none` for
the identity (`copy`, `toString`, `toSlice`). -/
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

/-- What a function on string positions lowers to (a position is its byte
offset, `Leanto.Impl`, "Positions"): a primitive, a definition in
`Leanto.Impl`, or one of its value arguments. -/
inductive PosFn where
  | prim (op : String)
  | impl (f : Name)
  /-- the `i`th value argument from the end (`0`: the last) -/
  | arg (i : Nat)
  /-- `p = endPos`: `nat_eq p (string_utf8_size s)` on `[s, p]` -/
  | atEnd
  /-- `nat_eq` on the last two value arguments (after the string) -/
  | eq
  /-- `Pos.Raw.next` on `[s, p]`: `p` plus the size of the character at `p`
  (written out, so that no function receives the string: in Rust that
  would clone it) -/
  | next
  /-- `Pos.Raw.atEnd` on `[s, p]`: `p ≥ utf8ByteSize s` -/
  | atEndRaw
  | zero

/-- The functions on string positions, on a `String` or a `String.Slice`
(whose positions count from its start, so that the same definitions
apply to its contents). Proof arguments are erased; the string comes
first, then the positions. -/
def posFns : List (Name × PosFn) := [
  -- sizes and bounds
  (``String.utf8ByteSize, .prim "string_utf8_size"), (``String.Slice.utf8ByteSize, .prim "string_utf8_size"),
  (``String.rawEndPos, .prim "string_utf8_size"), (``String.Slice.rawEndPos, .prim "string_utf8_size"),
  (``String.endPos, .prim "string_utf8_size"), (``String.Slice.endPos, .prim "string_utf8_size"),
  (``String.startPos, .zero), (``String.Slice.startPos, .zero),
  -- the primitives
  (``String.Pos.Raw.get, .prim "string_get"), (``String.get, .prim "string_get"),
  (``String.Pos.Raw.get', .prim "string_get"), (``String.get', .prim "string_get"),
  (``String.decodeChar, .prim "string_get"),
  (``String.Pos.get, .prim "string_get"), (``String.Slice.Pos.get, .prim "string_get"),
  (``String.Pos.Raw.isValid, .prim "string_is_valid"), (``String.Pos.Raw.isValidForSlice, .prim "string_is_valid"),
  (``String.Pos.Raw.prev, .prim "string_prev"), (``String.prev, .prim "string_prev"),
  (``String.Pos.Raw.extract, .prim "string_extract"), (``String.extract, .prim "string_extract"),
  -- raw positions
  (``String.Pos.Raw.get?, .impl ``Leanto.Impl.rawGet?), (``String.get?, .impl ``Leanto.Impl.rawGet?),
  (``String.Pos.Raw.get!, .impl ``Leanto.Impl.rawGetBang), (``String.get!, .impl ``Leanto.Impl.rawGetBang),
  (``String.Pos.Raw.next, .next), (``String.next, .next),
  (``String.Pos.Raw.next', .next), (``String.next', .next),
  (``String.Pos.Raw.atEnd, .atEndRaw), (``String.atEnd, .atEndRaw),
  -- valid positions, of a string or of a slice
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
  -- slices between positions (a slice is its contents)
  (``String.sliceFrom, .impl ``Leanto.Impl.sliceFrom), (``String.Slice.sliceFrom, .impl ``Leanto.Impl.sliceFrom),
  (``String.sliceTo, .impl ``Leanto.Impl.sliceTo), (``String.Slice.sliceTo, .impl ``Leanto.Impl.sliceTo),
  (``String.slice, .prim "string_extract"), (``String.Slice.slice, .prim "string_extract"),
  -- a slice built from its string and bounds is the contents between them
  (``String.Slice.mk, .prim "string_extract"),
  (``String.slice?, .impl ``Leanto.Impl.slice?), (``String.Slice.slice?, .impl ``Leanto.Impl.slice?),
  (``String.slice!, .impl ``Leanto.Impl.sliceBang), (``String.Slice.slice!, .impl ``Leanto.Impl.sliceBang)]

/-- A search or split with a pattern that takes positions or gives them
(`String.find? s pat`, `String.Pos.find p pat`, `String.split s pat`): the
operation (a split's name in `Leanto.Impl` is `{op}{kind}`; the searches
are runtime primitives), the index of the pattern's type and those of the
value arguments (the string, the position if any, the pattern). -/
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

/-- `Std.Iter.toList it` or `toArray` of the iterator of a `split`
(`isSplitIter`). -/
def splitIterOp? (n : Name) (args : Array (Arg .pure)) : Bool :=
  (n == ``Std.Iter.toList || n == ``Std.Iter.toArray) &&
    match args[0]? with | some (Arg.type α _) => isSplitIter α | _ => false

def ensureFn (n : Name) (usedBy : Option Name := none) : M Unit := do
  unless (← get).fnSeen.contains n || (← get).skip n do
    modify fun s => { s with fnSeen := s.fnSeen.insert n, fnQueue := s.fnQueue.push n,
                             usedBy := match usedBy with | some u => s.usedBy.insert n u | none => s.usedBy }

def typeInfo (n : Name) : FnM TypeInfo := do
  -- a slice is its contents: its fields (and a `match` on them) are rejected
  if n == ``String.Slice then throwError slicePositionsError
  lowerTy.ensureType n
  match (← getThe State).types[n]? with
  | some i => return i
  | none => throwError "internal: no type info for `{n}`"

/-- Apply `n` (of LCNF type `lcnfType`) to `args`, building the full
application with `mk`. Fewer arguments than parameters give a lambda over the
rest (eta expansion); more give an application of the result. -/
def applyConst (n : Name) (args : Array (Arg .pure)) (mk : List IR.Expr → IR.Expr)
    (lcnfType? : Option Expr := none) : FnM IR.Expr := do
  let lcnfType ← match lcnfType? with
    | some t => pure t
    | none =>
      let some ci := (← getEnv).find? n | throwError "`{n}` not found"
      Meta.MetaM.run' (toLCNFType ci.type)
  let arity := lcnfType.getForallBinderNames.length
  if args.size == arity then return mk (← valueArgs args)
  if args.size > arity then
    let first ← valueArgs (args.extract 0 arity)
    return .apply (mk first) (← valueArgs (args.extract arity args.size))
  let mut rest ← LCNF.instantiateForall lcnfType (args.map (·.toExpr))
  let mut ps := #[]
  while true do
    match rest with
    | .forallE b d body _ =>
      if !d.isErased then
        ps := ps.push (← fresh b, ← ty d)
      rest := body
    | _ => break
  let ret ← ty rest
  return .lambda ps.toList ret [.return_ (mk ((← valueArgs args) ++ ps.toList.map (.var ·.1)))]

/-- A typed primitive or hash table operation `n args` as the primitive `op`.
Instance arguments are dropped, even when a `let` shared with other calls
keeps them alive; a partial application (`probe.map s.contains`) becomes a
lambda; `withUnit` appends the `Unit` value of a set's map. -/
def tablePrim (n : Name) (args : Array (Arg .pure)) (op : String) (withUnit := false) :
    FnM IR.Expr := do
  if let some t := badCollection? n args then
    throwError "`{n}` from a `{t}` is not supported: only a `List` or an `Array` (inserting another table's elements depends on its order)"
  let some ci := (← getEnv).find? n | return .prim op (← valueArgs args)
  let mut insts := #[]
  let mut ty := ci.type
  for a in args do
    match ty with
    | .forallE _ d b bi =>
      -- (`Std.HashMap.insert` takes its `BEq`/`Hashable` as plain implicit
      -- arguments: an instance a `let` shares with `!=` is a value there)
      if bi.isInstImplicit || d.isAppOf ``BEq || d.isAppOf ``Hashable then insts := insts.push a
      -- the `BEq` instance the operation is given (a local one too, as a
      -- `let`; one that is not a closed term is rejected unless it comes
      -- from `deriving DecidableEq`)
      if d.isAppOf ``BEq && !op.startsWith "list_" then
        if let (Arg.fvar i, some (Arg.type k _)) := (a, args[0]?) then
          if let some v := (← get).beqVals[i]? then
            -- (a projection out of a bigger instance, e.g. of `Int`'s order
            -- package, is left to the check on the map's type)
            if !k.hasFVar && v.getAppFn.isConst then
              if let some m ← Meta.MetaM.run' (keyBEqError? s!"`{n}`" k v) then throwError m
      ty := b
    | _ => pure ()
  let instVs := (← valueArgs insts).filterMap fun | .var x => some x | _ => none
  applyConst n args fun vs =>
    let vs := vs.filter fun | .var x => !instVs.contains x | _ => true
    let vs := if arrayArgOps.contains op then listOfCollection n args vs else vs
    .prim op (if withUnit then vs ++ [.lit .unit] else vs)

/-- Is `e` an error of `keyBEqError?`? Such an error is final: `lowerFn` does
not retry the function from its stored LCNF, where the table operations are
specialisations with the instance built in (`Raw₀.insert._at_.f.spec_0`) and
no instance argument is left to check. -/
def isKeyBEqError (e : Exception) : CoreM Bool := do
  return ((← e.toMessageData.toString).splitOn "is not equality by value").length > 1

/-- The hash table (`Std.HashMap`, `HashSet`, `DHashMap` and their internals)
that constant `c` works on, for messages, and how well that names what the
user wrote: 3 for an operation (`HashSet.insert`), 2 for a constructor
(`HashSet.mk`, from `∅`), 0 for an internal Lean inlined (`DHashMap.mk`,
`Raw₀.insert`). -/
def hashTableOf? (c : Name) : Option (String × Nat) :=
  if c == ``Std.HashSet.mk then some ("`Std.HashSet`", 2)
  else if c == ``Std.HashMap.mk then some ("`Std.HashMap`", 2)
  else if (`Std.HashSet).isPrefixOf c || (`Std.HashMap).isPrefixOf c then some (s!"`{c}`", 3)
  else if (`Std.DHashMap).isPrefixOf c then some ("`Std.HashMap`", 0)
  else none

/-- Check the keys of every hash table in `code` (W1, audit/java/REPORT.md):
each `Std.HashMap`/`HashSet` operation, constructor and internal that takes a
`BEq` instance, whatever the instance is (a constant such as `instBEqCI`, an
application such as `instBEqProd …`, a local `let`; `beqVals` holds their
values), and each table type. A table that only lives in a local (built from
`∅` or `emptyWithCapacity`, never in a signature) reaches no other check:
its operations' instances are built into specialisations in the stored LCNF.
The first error that best names what the user wrote (`hashTableOf?`; a
table type: 1) is thrown. -/
partial def checkTableKeys (code : Code .pure) : FnM Unit := do
  let errs ← (go code).run #[]
  let best := errs.2.foldl (init := none) fun acc (p, m) =>
    match acc with
    | some (q, _) => if p > q then some (p, m) else acc
    | none => some (p, m)
  if let some (_, m) := best then throwError m
where
  check (what : String) (rank : Nat) (k : Expr) (inst? : Option Expr) :
      StateT (Array (Nat × MessageData)) FnM Unit := do
    let k ← substTy k
    if k.hasFVar || k.hasLooseBVars || !isValueKey (← getEnv) k then return
    if let some m ← Meta.MetaM.run' (keyBEqError? what k inst?) then
      modify (·.push (rank, m))
  /-- A table type in `t` (a `let`'s or a parameter's): its key with the
  type's own instance. -/
  checkTy (t : Expr) : StateT (Array (Nat × MessageData)) FnM Unit := do
    let found := t.find? fun e => match e.getAppFn.constName? with
      | some n => n == ``Std.HashMap || n == ``Std.HashSet || n == ``Std.DHashMap ||
          n == ``Std.DHashMap.Raw
      | none => false
    let some e := found | return
    let some k := e.getAppArgs[0]? | return
    let what := if e.isAppOf ``Std.HashSet then "`Std.HashSet`" else "`Std.HashMap`"
    check what (if e.isAppOf ``Std.HashSet || e.isAppOf ``Std.HashMap then 1 else 0) k none
  go (code : Code .pure) : StateT (Array (Nat × MessageData)) FnM Unit := do
    match code with
    | .let decl k =>
      checkTy decl.type
      if let .const c _ args _ := decl.value then
        if let some (what, rank) := hashTableOf? c then
          if let some ci := (← getEnv).find? c then
            let mut ty := ci.type
            for a in args do
              let .forallE _ d b _ := ty | break
              if d.isAppOf ``BEq then
                if let some k := d.getAppArgs[0]? then
                  -- the instance's value, if a `let` gives it; otherwise (a
                  -- parameter) the key type's own instance
                  let vals := (← getThe FnState).beqVals
                  let inst? := match a with
                    | .fvar i => vals[i]?
                    | _ => none
                  check what rank k inst?
              ty := b.instantiate1 a.toExpr
      go k
    | .fun decl k | .jp decl k =>
      for p in decl.params do checkTy p.type
      go decl.value; go k
    | .cases cs => for alt in cs.alts do go alt.getCode
    | _ => pure ()

/-- `T.ctorIdx a`, or `getObjTagNat a` with `a : T`, for a user inductive `T`:
`(T, a)`. -/
def ctorIdxOf? (env : Environment) (c : Name) (args : Array (Arg .pure)) : Option (Name × FVarId) :=
  match c, args with
  | ``getObjTagNat, #[.type (.const tn _) _, .fvar a] =>
    if (env.find? tn).any (· matches .inductInfo _) then some (tn, a) else none
  | .str tn "ctorIdx", #[.fvar a] =>
    if (env.find? tn).any (· matches .inductInfo _) then some (tn, a) else none
  | _, _ => none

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
def decEqOf? (ty : Expr) : Option Expr :=
  match ty with
  | .app (.const ``DecidableEq _) t => some t
  | .forallE _ t (.forallE _ t' (.app (.const ``Decidable _)
      (.app (.app (.app (.const ``Eq _) _) (.bvar 1)) (.bvar 0))) _) _ =>
    if t == t' then some t else none
  | _ => none

/-- `x = y` on the constructor indices of two values of an enum-like
inductive, or of one and a literal: the values compared directly. -/
def enumEq? (args : Array (Arg .pure)) : FnM (Option IR.Expr) := do
  let #[.fvar x, .fvar y] := args.filter (· matches .fvar _) | return none
  let st ← get
  let some (tn, a) := st.enumIdx[x]? | return none
  unless isEnumLike (← getEnv) tn do return none
  let info ← typeInfo tn
  match st.enumIdx[y]?, st.natLits[y]? with
  | some (tn', b), _ =>
    if tn' != tn then return none
    return some (.prim "enum_eq" [← varOf a, ← varOf b])
  | none, some k =>
    let some (c, _) := info.ctors[k]? | return none
    return some (.prim "enum_eq" [← varOf a, .construct tn (localBase (Name.mkSimple c.getString!)) []])
  | none, none => return none

/-- The message Lean prints when `n` (a `!` accessor) panics: its own
`panic!` (`PANIC at List.get!Internal Init.GetElem:333:18: invalid index`,
read from its definition, so it follows the Lean version), or for the
`@[extern]` array operations the C runtime's `Error: index out of bounds`. -/
def bangMessage (n : Name) : CoreM String := do
  let env ← getEnv
  let some v := (env.find? n).bind (·.value?) | return "Error: index out of bounds"
  let lit? (e : Expr) : Option String := match e with | .lit (.strVal s) => some s | _ => none
  let isMsg (e : Expr) := e.isAppOfArity ``panicWithPosWithDecl 7 &&
    (e.getAppArgs.extract 2 7).all fun a => (lit? a).isSome || a.nat?.isSome
  -- in the definition, or in its auxiliary ones (`List.get!Internal._f`, the
  -- body of its structural recursion)
  let aux := v.getUsedConstants.filterMap fun c => if n.isPrefixOf c then (env.find? c).bind (·.value?) else none
  let found := (#[v] ++ aux).findSome? (·.find? isMsg)
  match found with
  | some e =>
    let as := e.getAppArgs
    let str (i : Nat) := (lit? as[i]!).getD ""
    let num (i : Nat) := as[i]!.nat?.getD 0
    return s!"PANIC at {str 3} {str 2}:{num 4}:{num 5}: {str 6}"
  | none => return "Error: index out of bounds"

/-- A function on string positions (`posFns`), a search or split with a
pattern (`stringSearchFn?`), a position's constructor, the size of a slice
as Lean inlines it (`sliceBounds`), or the list of a split's pieces. -/
def lowerPosConst? (n : Name) (args : Array (Arg .pure)) : FnM (Option IR.Expr) := do
  -- `⟨n⟩ : Pos.Raw`, `⟨off, h⟩ : s.Pos`: the offset
  if n == ``String.Pos.Raw.mk || n == ``String.Pos.mk || n == ``String.Slice.Pos.mk then
    return some (← applyConst n args fun vs => vs.getLast?.getD (.lit (.nat 0)))
  if n == ``Nat.sub then
    if let #[.fvar a, .fvar b] := args then
      let sb := (← get).sliceBounds
      if let (some (sa, true), some (sb', false)) := (sb[a]?, sb[b]?) then
        if sa == sb' then return some (.prim "string_utf8_size" [← varOf sa])
  if let some f := posFns.lookup n then
    let r ← match f with
      | .prim op => applyConst n args (.prim op)
      | .impl g =>
        ensureFn g (← read).self
        applyConst n args (.call g)
      | .arg i => applyConst n args fun vs => vs.reverse[i]?.getD (.lit .unit)
      | .atEnd => applyConst n args fun vs => match vs with
        | [s, p] => .prim "nat_eq" [p, .prim "string_utf8_size" [s]]
        | vs => .prim "nat_eq" vs
      | .eq => applyConst n args fun vs => .prim "nat_eq" (vs.drop (vs.length - 2))
      | .zero => applyConst n args fun _ => .lit (.nat 0)
      | .next =>
        ensureFn ``Char.utf8Size (← read).self
        applyConst n args fun vs => match vs with
          | [s, p] => .prim "nat_add" [p, .call ``Char.utf8Size [.prim "string_get" [s, p]]]
          | vs => .prim "nat_add" vs
      | .atEndRaw => applyConst n args fun vs => match vs with
        | [s, p] => .prim "nat_le" [.prim "string_utf8_size" [s], p]
        | vs => .prim "nat_le" vs
    return some r
  if let some (op, ti, pos) := stringSearchFn? n then
    let some (Arg.type ρ _) := args[ti]? | throwError "partial application of `{n}` is not supported"
    let kind ← if ρ.isConstOf ``String || ρ.isConstOf ``String.Slice then pure "S"
      else if ρ.isConstOf ``Char then pure "C"
      else if ρ matches .forallE _ (.const ``Char _) (.const ``Bool _) _ then pure "P"
      else throwError "`{n}` is supported with a `String`, `Char` or `Char → Bool` pattern (not `{ρ}`)"
    unless pos.all (· < args.size) do throwError "partial application of `{n}` is not supported"
    let vs ← valueArgs (pos.toArray.map (args[·]!))
    -- searches: runtime primitives, which read the string where it is
    -- (`string_find` with a predicate, `string_find_str` with a string)
    if let (some s, some pat) := (vs.head?, vs.getLast?) then
      let q := if vs.length == 3 then vs[1]! else .lit (.nat 0)
      let pred ← if kind == "C" then do
          let x ← fresh `c
          pure (IR.Expr.lambda [(x, .char)] .bool [.return_ (.prim "char_eq" [.var x, pat])])
        else pure pat
      let size := IR.Expr.prim "string_utf8_size" [s]
      let fwd := if kind == "S" then IR.Expr.prim "string_find_str" [s, pat, q] else .prim "string_find" [s, pred, q]
      match op with
      | "stringFind?" => return some fwd
      | "stringFind" | "posFind" => return some (.prim "option_get_d" [fwd, size])
      | "stringRevFind?" | "posRevFind?" =>
        if kind == "S" then throwError "`{n}` with a `{ρ}` pattern is not supported"
        return some (.prim "string_rev_find" [s, pred, if vs.length == 3 then q else size])
      | _ => pure ()
    let impl := Name.mkStr `Leanto.Impl s!"{op}{kind}"
    unless (← getEnv).contains impl do
      throwError "`{n}` with a `{ρ}` pattern is not supported"
    ensureFn impl (← read).self
    return some (.call impl vs)
  if splitIterOp? n args then
    let some (Arg.fvar it) := args[3]? | throwError "partial application of `{n}` is not supported"
    let x ← varOf it
    return some (if n == ``Std.Iter.toList then x else .prim "array_to_list" [x])
  return none

/-- `!` accessors out of range: like Lean, print its message, then go on with
the value the primitive gives (`default`, the array unchanged or empty):
`panic_unless ok msg value`. Every part is a value already bound (LCNF
arguments are variables), so repeating `xs` and `i` costs nothing. -/
def bangOps : List (Name × String × Bool) := [(``List.get!Internal, "list_get_bang", false),
  (``Array.get!Internal, "list_get_bang", true), (``Array.eraseIdx!, "array_erase_idx_bang", true),
  (``Array.set!, "array_set", true)]

/-- Specialisations of the library's `unsafe` fast paths that stand for a safe
definition (`implemented_by`) and that leanto translates as written: the loop
`for x in arr` compiles to (`Array.forIn'Unsafe.loop`, which reads the array
by a `USize` index, a `Nat` here). -/
def trustedUnsafe (n : Name) : Bool :=
  match specBase? n with
  | some b => (privateToUserName? b).getD b == `Array.forIn'Unsafe.loop
  | none => false

/-- `USize` operations on a `for` loop's index or size (`FnState.natIdx`),
which are `Nat`s: the operations of `Array.forIn'Unsafe.loop`. -/
def loopIndexOps : List (Name × String) :=
  [(``USize.add, "nat_add"), (``USize.decLt, "nat_lt"), (``USize.decLe, "nat_le"),
   (``USize.decEq, "nat_eq"), (``instDecidableEqUSize, "nat_eq")]

/-- A `USize` literal or `xs.usize` that the user's code shares with a `for`
loop (a `UInt64`, not in `FnState.natIdx`), where the loop wants a `Nat`:
the literal as a `Nat`, `xs`'s size. -/
def loopIndexArg? (id : FVarId) : FnM (Option IR.Expr) := do
  let st ← get
  if st.natIdx.contains id then return none
  if let some v := st.usizeLits[id]? then return some (.lit (.nat v))
  if let some xs := st.usizeArrs[id]? then return some (.prim "array_size" [← varOf xs])
  return none

/-- The value arguments of an operation on a `for` loop's index: a `USize`
literal is a `Nat` literal there (`FnState.usizeLits`). -/
def loopIndexArgs (args : Array (Arg .pure)) : FnM (List IR.Expr) := do
  let mut out := #[]
  for a in args do
    if let .fvar id := a then
      if let some e ← loopIndexArg? id then out := out.push e; continue
    out := out ++ (← valueArgs #[a])
  return out.toList

/-- `xs.uget i` and the `USize` operations on a `for` loop's index (a `Nat`,
`FnState.natIdx`); `none` for the others, which `uintPrims` maps as
`UInt64`'s. -/
def lowerUSize? (n : Name) (args : Array (Arg .pure)) : FnM (Option IR.Expr) := do
  let idx := (← get).natIdx
  let onIdx := args.any fun | .fvar id => idx.contains id | _ => false
  if n == ``Array.uget then
    if onIdx then return some (.prim "array_get" (← loopIndexArgs args))
    return some (← applyConst n args fun
      | [xs, i] => .prim "array_get" [xs, .prim "uint64_to_nat" [i]]
      | vs => .prim "array_get" vs)
  unless onIdx do return none
  if n == ``USize.toNat then
    if let [x] ← loopIndexArgs args then return some x
  if let some op := loopIndexOps.lookup n then
    let vs ← loopIndexArgs args
    if vs.length == 2 then return some (.prim op vs)
  if n.getRoot == `USize then
    throwError "internal: `{n}` on the index of a `for` loop over an array"
  return none

/-- Lower a constant application `n args`. -/
def lowerConst (n : Name) (args : Array (Arg .pure)) : FnM IR.Expr := do
  -- string positions: byte offsets (`posFns`, `stringSearchFn?`)
  if let some r ← lowerPosConst? n args then return r
  -- string slicing and patterns (`Leanto.Impl`, "Slicing and patterns")
  if let some impl := stringPlainFn? n then
    match impl with
    | none => return ← applyConst n args fun | [x] => x | vs => vs.head!
    | some f =>
      ensureFn f (← read).self
      return ← applyConst n args (.call f)
  if let some (op, si, pi, ri) := stringPatternFn? n then
    let some (Arg.type ρ _) := args[0]? | throwError "partial application of `{n}` is not supported"
    let kind ← if ρ.isConstOf ``String || ρ.isConstOf ``String.Slice then pure "S"
      else if ρ.isConstOf ``Char then pure "C"
      else if ρ matches .forallE _ (.const ``Char _) (.const ``Bool _) _ then pure "P"
      else throwError "`{n}` is supported with a `String`, `Char` or `Char → Bool` pattern (not `{ρ}`)"
    if op == "Replace" then
      let some (Arg.type α _) := args[4]? | throwError "partial application of `{n}` is not supported"
      unless α.isConstOf ``String || α.isConstOf ``String.Slice do
        throwError "`{n}` is supported with a `String` replacement (not `{α}`)"
    let impl := match op, kind with
      | "StartsWith", "S" => ``Leanto.Impl.stringStartsWith
      | "StartsWith", "C" => ``Leanto.Impl.stringStartsWithChar
      | "EndsWith", "S" => ``Leanto.Impl.stringEndsWith
      | "EndsWith", "C" => ``Leanto.Impl.stringEndsWithChar
      | _, _ => Name.mkStr `Leanto.Impl s!"string{op}{kind}"
    let pos := [si, pi] ++ ri.toList
    unless pos.all (· < args.size) do throwError "partial application of `{n}` is not supported"
    -- substring search: each host's own, which is right on code points
    if kind == "S" && (op == "Contains" || op == "Replace") then
      return .prim (if op == "Contains" then "string_contains" else "string_replace")
        (← valueArgs (pos.toArray.map (args[·]!)))
    ensureFn impl (← read).self
    return .call impl (← valueArgs (pos.toArray.map (args[·]!)))
  let env ← getEnv
  -- equality on an enum-like inductive: the host's `==`
  if n == ``instDecidableEqNat || n == ``Nat.decEq || n == ``Nat.beq then
    if let some e ← enumEq? args then return e
  -- a `DecidableEq` instance of one (derived or not: it decides `a = b`,
  -- so it is equality whatever its body), applied to two values
  if let some (.const tn _) := (env.find? n).bind (decEqOf? ·.type) then
    if let #[.fvar a, .fvar b] := args then
      if isEnumLike env tn then
        return .prim "enum_eq" [← varOf a, ← varOf b]
  -- a constructor index Lean inlined: the type's own `ctorIdx`
  if n == ``getObjTagNat then
    if let some (tn, a) := ctorIdxOf? env n args then
      let f := tn.str "ctorIdx"
      ensureFn f (← read).self
      return .call f [← varOf a]
  let vargs ← valueArgs args
  match n with
  | ``Bool.true => return .lit (.bool true)
  | ``Bool.false => return .lit (.bool false)
  | ``Unit.unit | ``PUnit.unit => return .lit .unit
  | ``Nat.zero => return .lit (.nat 0)
  -- builtin constructors: through `applyConst`, so that a partial application
  -- (`xs.map (List.cons 0)`; LCNF eta-expands those, but nothing relies on
  -- it) becomes a lambda instead of a primitive with too few arguments
  | ``Nat.succ => applyConst n args fun vs => .prim "nat_add" (vs ++ [.lit (.nat 1)])
  | ``List.nil => applyConst n args (.prim "list_nil")
  | ``List.cons => applyConst n args (.prim "list_cons")
  | ``Option.none => applyConst n args (.prim "option_none")
  | ``Option.some =>
    let op ← match (args[0]? : Option (Arg .pure)) with
      | some (.type t _) => pure (if ← nullableArg t then "option_some_boxed" else "option_some")
      | _ => pure "option_some"
    applyConst n args (.prim op)
  | ``Prod.mk => applyConst n args (.prim "prod_mk")
  -- `⟨v, h⟩ : Fin n` is `v`; `⟨a, h⟩ : Vector α n` is `a`
  | ``Fin.mk | ``Vector.mk =>
    -- the bound `n` (a value) comes first, the proof is erased
    match vargs with
    | [_, v] => return v
    | _ => throwError "partial application of `{n}` is not supported"
  -- a subtype is its value; `attach` pairs each element with a proof, erased
  | ``Subtype.mk | ``Subtype.val | ``List.attach | ``List.attachWith | ``List.unattach
  | ``Array.attach | ``Array.attachWith | ``Array.unattach =>
    match vargs.getLast? with
    | some v => return v
    | none => throwError "partial application of `{n}` is not supported yet"
  | ``Except.ok => applyConst n args (.prim "except_ok")
  | ``Except.error => applyConst n args (.prim "except_error")
  | ``Array.mk => applyConst n args (.prim "array_to_list")
  | ``Char.mk => applyConst n args fun vs => .prim "char_of_nat" [.prim "uint32_to_nat" vs]
  -- `@[extern]` string functions whose Lean bodies work on UTF-8 bytes
  | ``String.decLE => applyConst n args fun
    | [a, b] => .prim "bool_not" [.prim "string_lt" [b, a]]
    | vs => .prim "string_le" vs
  | ``String.isEmpty => applyConst n args fun
    | [a] => .prim "string_eq" [a, .lit (.str "")]
    | vs => .prim "string_is_empty" vs
  | ``String.splitOnAux =>
    let st ← get
    match args with
    | #[.fvar str, .fvar sep, .fvar b, .fvar i, .fvar j, .fvar acc] =>
      unless [b, i, j].all st.zeroPos.contains && st.nils.contains acc do
        throwError "`String.splitOnAux` from a position other than the start is not supported (it works on UTF-8 byte positions)"
      return .prim "string_split_on" [← varOf str, ← varOf sep]
    | _ => throwError "`String.splitOnAux` is only supported as the start of `String.splitOn`"
  | ``String.compare =>
    ensureFn ``Leanto.Impl.stringCompare (← read).self
    applyConst ``Leanto.Impl.stringCompare args (.call ``Leanto.Impl.stringCompare)
  | ``String.isPrefixOf =>
    -- `p.isPrefixOf s` is `s.startsWith p`
    ensureFn ``Leanto.Impl.stringStartsWith (← read).self
    applyConst n args fun
      | [p, s] => .call ``Leanto.Impl.stringStartsWith [s, p]
      | vs => .call ``Leanto.Impl.stringStartsWith vs.reverse
  | ``String.Slice.isEmpty => applyConst n args fun
    | [a] => .prim "string_eq" [a, .lit (.str "")]
    | vs => .prim "string_is_empty" vs
  | ``String.isNat | ``String.toNat? | ``String.isInt | ``String.toInt? =>
    let impl := match n with
      | ``String.isNat => ``Leanto.Impl.stringIsNat
      | ``String.toNat? => ``Leanto.Impl.stringToNat?
      | ``String.isInt => ``Leanto.Impl.stringIsInt
      | _ => ``Leanto.Impl.stringToInt?
    ensureFn impl (← read).self
    applyConst impl args (.call impl)
  -- a hash table's wrappers are the table itself (`HashSet.mk m`,
  -- `HashMap.mk m` from inlined operations); a fresh table is the empty map
  | ``Std.DHashMap.Raw.mk => return .prim "map_empty" []
  | ``Std.HashMap.mk | ``Std.HashSet.mk =>
    let i := if n == ``Std.HashMap.mk then 4 else 3
    let some (Arg.fvar id) := args[i]? | throwError "partial application of `{n}` is not supported"
    varOf id
  -- `panic!`, `get!`, `xs[i]!`: Lean prints the message and goes on with
  -- `default` (docs/design.md §3.4)
  | ``panicCore =>
    let [inst, msg] := vargs | throwError "partial application of `panicCore` is not supported"
    return .prim "panic" [msg, .field inst "default"]
  -- `Decidable` is a `Bool` at run time (docs/design.md §3.2): never build the
  -- structure (`Decidable.intro b proof` is `b`)
  | ``Decidable.isTrue => return .lit (.bool true)
  | ``Decidable.isFalse => return .lit (.bool false)
  | ``Decidable.intro =>
    let some b := vargs.head? | throwError "partial application of `Decidable.intro` is not supported"
    return b
  | _ => do
  if let some (_, op, isArray) := bangOps.find? (·.1 == n) then
    let msg ← bangMessage n
    return ← applyConst n args fun vs =>
      -- the list or array and the index: after the instance, if any
      let (xs, i) := match op, vs with
        | "list_get_bang", [_, xs, i] | _, xs :: i :: _ => (xs, i)
        | _, _ => (.lit .unit, .lit .unit)
      let size := .prim (if isArray then "array_size" else "list_length") [xs]
      .prim "panic_unless" [.prim "nat_lt" [i, size], .lit (.str msg), .prim op vs]
  if let some e ← lowerUSize? n args then return e
  if let some op := typedPrimOf? env n args then
    return ← tablePrim n args (← boxedOp n args op)
  if let some i := casts.lookup n then
    return ← applyConst n args fun vs => vs[i]?.getD (.lit .unit)
  -- `UInt8.toUInt32` and the other width conversions: through `Nat`
  -- (widening keeps the value, narrowing wraps)
  if let some (a, b) := uintConv? n then
    return ← applyConst n args fun vs => .prim s!"uint{b}_of_nat" [.prim s!"uint{a}_to_nat" vs]
  if let some op := primOf? n then
    return ← applyConst n args (.prim (← boxedOp n args op))
  if let some (_, op, withUnit) := setPrims.find? (·.1 == n) then
    let key := args[0]?.bind fun | .type t _ => some t | _ => none
    if let some k := key then
      unless isValueKey (← getEnv) k do
        throwError "`{n}` on elements of type `{k}` is not supported yet: generated sets compare elements by value, so they must be `Nat`, `Int`, `String`, `Char`, `Bool`, `UIntN`, or pairs, structures and enums of those"
    -- the value arguments after the instances: the set, then the element
    -- (`emptyWithCapacity`'s capacity is dropped)
    if op == "map_empty" then return .prim op []
    return ← tablePrim n args op withUnit
  if (`Std.HashSet).isPrefixOf n then
    if setOrdered.contains n then
      throwError "`{n}` is not supported: its result depends on the order of the set's elements, which comes from Lean's hash table layout. Keep a list of the elements alongside the set instead, or only use the list in ways that ignore its order (`HashSet.ofList (s.toList.map f)`, `length`, `any`, `all`, `contains`)"
    throwError "`{n}` has no native mapping yet; supported on `Std.HashSet`: `insert`, `contains`/`∈`, `erase`, `size`, `isEmpty`, `emptyWithCapacity`/`\{}`, `∪`, `∩`, `\\`, `filter`, `all`, `any`, `==`, `ofList`, `ofArray`, `insertMany`"
  -- a compiler specialisation of a mapped map operation (`Raw₀.contains._at_
  -- ….spec_2`, in the stored LCNF of do-blocks): the instances are fixed, and
  -- the map's type was checked where it was lowered
  if let some base := specBase? n then
    if let some op := mapPrims.lookup base then return .prim op vargs
  if (`Std.HashMap).isPrefixOf n || (`Std.DHashMap).isPrefixOf n then
    let key := args[0]?.bind fun | .type t _ => some t | _ => none
    if let some k := key then
      unless isValueKey (← getEnv) k do
        throwError "`{n}` on keys of type `{k}` is not supported yet: generated maps compare keys by value, so keys must be `Nat`, `Int`, `String`, `Char`, `Bool`, `UIntN`, or pairs, structures and enums of those"
    if mapOrdered.contains n then
      throwError "`{n}` is not supported: its result depends on the order of the map's entries, which comes from Lean's hash table layout. Iterate over a list of the keys instead (e.g. `peers.map (m.getD · d)`), or only use the list in ways that ignore its order (`HashSet.ofList (m.keys.map f)`, `length`, `any`, `all`, `contains`)"
    throwError "`{n}` has no native mapping yet; supported on `Std.HashMap`: `insert`, `get?`/`m[k]?`, `getD`, `contains`/`∈`, `erase`, `size`, `isEmpty`, `insertIfNew`, `alter`, `modify`, `∪`, `∩`, `\\`, `filter`, `all`, `any`, `ofList`, `ofArray`, `insertMany`"
  if isExtern env n then
    throwError "`{n}` is implemented natively in Lean (`@[extern]`) and has no leanto primitive yet"
  match env.find? n with
  | some (.ctorInfo cv) =>
    let info ← typeInfo cv.induct
    let some (_, fields) := info.ctors.find? (·.1 == n) | throwError "internal: ctor `{n}`"
    -- positional args after the type's parameters, matched with field names
    let fieldArgs := args.toList.drop cv.numParams
    unless fieldArgs.length == fields.length do
      throwError "partial application of constructor `{n}` is not supported yet"
    let mut named := #[]
    for (a, f) in fieldArgs.zip fields do
      if let some f := f then
        match a with
        | .fvar id => named := named.push (f, ← varOf id)
        | _ => throwError "internal: constructor argument"
    -- a copy of the type at nullable arguments (`lowerTy.namedTy`) is a type of its own
    let mut tn := cv.induct
    if cv.numParams > 0 then
      let tyArgs := args.toList.take cv.numParams |>.map fun
        | .type t _ => t
        | .fvar id => .fvar id
        | _ => .const ``lcErased []
      try
        if let .named m _ ← ty (mkAppN (.const cv.induct []) tyArgs.toArray) then tn := m
      catch _ => pure ()
    return .construct tn (localBase (Name.mkSimple n.getString!)) named.toList
  | some (.defnInfo _) | some (.opaqueInfo _) =>
    let target := (← instCall? n args).getD n
    ensureFn target (← read).self
    applyConst n args (.call target)
  | some (.inductInfo _) => throwError "types as values are not supported: `{n}`"
  | none =>
    -- a compiler specialisation, only in the stored LCNF (do-blocks)
    let some d := getDeclCore? env baseExt n | throwError "`{n}` is not supported"
    ensureFn n (← read).self
    applyConst n args (.call n) (some d.type)
  | _ => throwError "`{n}` is not supported"

/-- A function value applied to arguments, `f a₁ … aₙ`, against the arity of
its type: with fewer arguments than it takes (`xs.filter (f k)`, Lean's own
`List.eraseDups`), a lambda over the missing ones, as `applyConst` does for
constants; with more (its result is a function), a call of the call. -/
def applyVar (f : FVarId) (args : Array (Arg .pure)) : FnM IR.Expr := do
  let fv ← varOf f
  let vs ← valueArgs args
  match (← get).tys[f]? with
  | some (.fn ps r) =>
    if vs.length == ps.length then return .apply fv vs
    if vs.length > ps.length then
      return .apply (.apply fv (vs.take ps.length)) (vs.drop ps.length)
    let mut xs := #[]
    for t in ps.drop vs.length do
      xs := xs.push (← fresh `a, t)
    return .lambda xs.toList r [.return_ (.apply fv (vs ++ xs.toList.map (.var ·.1)))]
  | _ => return .apply fv vs

mutual

partial def lowerCode (c : Code .pure) : FnM (List Stmt) := do
  match c with
  | .let decl k =>
    -- self tail call: `let r := self args; return r`
    if let .const f _ args _ := decl.value then
      if let .return r := k then
        let ctx ← read
        -- in an instance (`instCall?`), a call of its function at the same types
        let f ← match (← getThe State).insts.find? ctx.self with
          | some (base, _) => if f == base then pure ((← instCall? f args).getD f) else pure f
          | none => pure f
        if f == ctx.self && r == decl.fvarId && !ctx.inLambda && !ctx.noLoop then
          let vargs ← valueArgs args
          if vargs.length == ctx.selfParams.length then
            modify fun s => { s with loops := true }
            let targets := (ctx.selfParams.zip vargs).filter fun (p, e) =>
              match e with | .var v => v != p | _ => true
            return [.assign targets, .continue_]
    if (← get).erased.contains decl.fvarId then return (← lowerCode k)
    if let some op := nativeBEq? decl.type then
      if ofOrderPackage decl.value then
        let t ← ty decl.type
        let .app _ elemTy := decl.type | unreachable!
        let et ← ty elemTy
        let n ← bind decl.fvarId decl.binderName t
        let lam := IR.Expr.lambda [("a", et), ("b", et)] .bool [.return_ (.prim op [.var "a", .var "b"])]
        return .let_ n t (.construct ``BEq "mk" [("beq", lam)]) :: (← lowerCode k)
    match decl.value with
    | .lit (.nat k) =>
      modify fun s => { s with natLits := s.natLits.insert decl.fvarId k,
                               zeros := if k == 0 then s.zeros.insert decl.fvarId else s.zeros }
    | .lit (.usize v) => modify fun s => { s with usizeLits := s.usizeLits.insert decl.fvarId v.toNat }
    | .const ``Array.usize _ #[_, .fvar xs] _ =>
      modify fun s => { s with usizeArrs := s.usizeArrs.insert decl.fvarId xs }
    | .const ``List.nil _ _ _ => modify fun s => { s with nils := s.nils.insert decl.fvarId }
    | .const c _ args _ =>
      if let some (tn, a) := ctorIdxOf? (← getEnv) c args then
        modify fun s => { s with enumIdx := s.enumIdx.insert decl.fvarId (tn, a) }
      -- iteration whose order cannot matter: the host's order will do
      if let some op := iterOps.lookup c then
        if (← get).orderFree.contains decl.fvarId then
          let some (.fvar m) := args.toList.reverse.head? | throwError "partial application of `{c}`"
          let t ← ty decl.type
          let n ← bind decl.fvarId decl.binderName t
          return .let_ n t (.prim op [← varOf m]) :: (← lowerCode k)
      if c == ``String.Pos.Raw.mk then
        if let #[.fvar z] := args then
          if (← get).zeros.contains z then
            -- an argument of `splitOnAux` (which drops it), or a position
            -- like any other: the literal `0` where it is used (`varOf`)
            modify fun s => { s with zeroPos := s.zeroPos.insert decl.fvarId,
                                     tys := s.tys.insert decl.fvarId .nat }
            return (← lowerCode k)
    | _ => pure ()
    -- a slice's bounds, in `endExclusive - startInclusive` (`sliceBounds`)
    match decl.value with
    | .proj ``String.Slice i s _ =>
      if i == 1 || i == 2 then
        modify fun st => { st with sliceBounds := st.sliceBounds.insert decl.fvarId (s, i == 2) }
        return (← lowerCode k)
    | .proj tn 0 s _ =>
      if tn == ``String.Pos || tn == ``String.Pos.Raw then
        if let some b := (← get).sliceBounds[s]? then
          modify fun st => { st with sliceBounds := st.sliceBounds.insert decl.fvarId b }
          return (← lowerCode k)
    | _ => pure ()
    match decl.value with
    | .erased =>
      modify fun s => { s with erased := s.erased.insert decl.fvarId }
      lowerCode k
    | .proj ``Decidable _ s _ =>
      -- `Decidable` is a `Bool` at run time: `d # 0` is `d`
      let n ← nameOf s
      modify fun st => { st with names := st.names.insert decl.fvarId n,
                                 tys := st.tys.insert decl.fvarId .bool }
      lowerCode k
    | v =>
      -- the inside of a map (`m.inner`, `⟨m.inner.inner, _⟩`) is the map
      if isHashMapInternal decl.type then
        let at? (args : Array (Arg .pure)) (i : Nat) : Option FVarId :=
          match args[i]? with | some (.fvar id) => some id | _ => none
        let src? : Option FVarId := match v with
          | .proj _ 0 s _ => some s
          | .const ``Subtype.mk _ args _ => at? args 2
          | .const ``Std.DHashMap.mk _ args _ => at? args 4
          | _ => none
        if let some s := src? then
          if let some n := (← get).names[s]? then
            let t ← tyOf s
            modify fun st => { st with names := st.names.insert decl.fvarId n,
                                       tys := st.tys.insert decl.fvarId t }
            return (← lowerCode k)
        -- a fresh table, or the result of a (specialised) map operation on one
        if let some (kt, vt) := internalMapArgs? decl.type then
          let e ← lowerLetValue v
          let t := Ty.map (← ty kt) (← ty vt)
          let n ← bind decl.fvarId decl.binderName t
          if e matches .prim "map_empty" _ then
            modify fun s => { s with temps := s.temps.erase n }
          return .let_ n t e :: (← lowerCode k)
      if decl.type.isErased then
        modify fun s => { s with erased := s.erased.insert decl.fvarId }
        return (← lowerCode k)
      -- `HashMap.mk m`, `HashSet.mk m`: another name for the table `m`
      if let .const c _ args _ := v then
        if c == ``Std.HashMap.mk || c == ``Std.HashSet.mk then
          if let some (Arg.fvar s) := args[if c == ``Std.HashMap.mk then 4 else 3]? then
            if let some n := (← get).names[s]? then
              let t ← tyOf s
              modify fun st => { st with names := st.names.insert decl.fvarId n,
                                         tys := st.tys.insert decl.fvarId t }
              return (← lowerCode k)
      let mut e ← lowerLetValue v
      -- `xs.usize` other than a `for` loop's size: a `UInt64`
      if v matches .const ``Array.usize .. then
        unless (← get).natIdx.contains decl.fvarId do e := .prim "uint64_of_nat" [e]
      -- name the operation whose result has the unsupported type
      let t ← try varTy decl.fvarId decl.type catch err =>
        match v with
        | .const n .. => throwError "{err.toMessageData} (the result of `{n}`)"
        | _ => throw err
      let n ← bind decl.fvarId decl.binderName t
      -- an empty map has no element type of its own: keep the typed `let`
      if e matches .prim "map_empty" _ then
        modify fun s => { s with temps := s.temps.erase n }
      -- likewise a generic call with no value arguments (an instance such as
      -- `Array.instInhabited`): only the `let` says how it is instantiated
      if let .const _ _ args _ := v then
        if e matches .call _ [] && args.any (· matches .type ..) then
          modify fun s => { s with temps := s.temps.erase n }
      return .let_ n t e :: (← lowerCode k)
  | .fun decl k _ =>
    if (← get).erased.contains decl.fvarId then return (← lowerCode k)
    let t ← ty (← LCNF.instantiateForall decl.type (decl.params.map (mkFVar ·.fvarId)))
    let lam ← lowerLambda decl.params decl.value t
    let n ← bind decl.fvarId decl.binderName (.fn (lam.1.map (·.2)) t)
    return .let_ n (.fn (lam.1.map (·.2)) t) (.lambda lam.1 t lam.2) :: (← lowerCode k)
  | .jp decl k =>
    if jumpsPast decl.fvarId false k then
      -- a local function, called by each `goto`
      let t ← ty (← LCNF.instantiateForall decl.type (decl.params.map (mkFVar ·.fvarId)))
      let lam ← lowerLambda decl.params decl.value t
      let fnTy := Ty.fn (lam.1.map (·.2)) t
      let n ← bind decl.fvarId decl.binderName fnTy
      modify fun s => { s with jpFns := s.jpFns.insert decl.fvarId n }
      return .let_ n fnTy (.lambda lam.1 t lam.2) :: (← lowerCode k)
    -- A join point becomes variables assigned by each `goto` followed by its
    -- body: control falls through to it (docs/design.md §3.2).
    let mut declares := #[]
    let mut ps := #[]
    for p in decl.params do
      if p.type.isErased then
        modify fun s => { s with erased := s.erased.insert p.fvarId }
      else
        let t ← varTy p.fvarId p.type
        let n ← bind p.fvarId p.binderName t
        declares := declares.push (Stmt.declare n t)
        ps := ps.push n
    modify fun s => { s with jps := decl.fvarId :: s.jps, jpParams := s.jpParams.insert decl.fvarId ps.toList }
    let kStmts ← lowerCode k
    modify fun s => { s with jps := s.jps.drop 1 }
    let body ← lowerCode decl.value
    return declares.toList ++ kStmts ++ body
  | .jmp f args =>
    let st ← get
    if let some n := st.jpFns[f]? then
      return [.return_ (.apply (.var n) (← valueArgs args))]
    unless st.jps.head? == some f do
      throwError "unsupported join point: a jump past an enclosing join point"
    let ps := st.jpParams[f]?.getD []
    let vargs ← valueArgs args
    let targets := (ps.zip vargs).filter fun (p, e) => match e with | .var v => v != p | _ => true
    return if targets.isEmpty then [] else [.assign targets]
  | .cases cs => lowerCases cs
  | .return id =>
    if (← get).erased.contains id then return [.return_ (.lit .unit)]
    return [.return_ (← varOf id)]
  | .unreach _ => return [.unreachable_]
  | _ => throwError "internal: impure code"

partial def lowerLetValue (v : LetValue .pure) : FnM IR.Expr := do
  match v with
  | .lit (.nat n) => return .lit (.nat n)
  | .lit (.str s) => return .lit (.str s)
  | .lit (.uint8 v) => return .lit (.nat v.toNat)
  | .lit (.uint16 v) => return .lit (.nat v.toNat)
  | .lit (.uint32 v) => return .lit (.nat v.toNat)
  | .lit (.uint64 v) => return .lit (.nat v.toNat)
  | .lit (.usize v) => return .lit (.nat v.toNat)
  | .const n _ args _ =>
    let e ← lowerConst n args
    -- a `USize` literal passed as a `for` loop's size or index: a `Nat`
    if trustedUnsafe n then
      if let .call f vs := e then
        if vs.length == args.size then
          let mut out := #[]
          for ((v, a), k) in (vs.zip args.toList).zipIdx do
            let mut e := v
            if let .fvar id := a then
              if k + 3 == args.size || k + 2 == args.size then
                if let some x ← loopIndexArg? id then e := x
            out := out.push e
          return .call f out.toList
    return e
  | .fvar f args => applyVar f args
  | .proj tn i s _ =>
    if tn == ``String.Slice then throwError slicePositionsError
    let x ← varOf s
    if tn == ``Array || tn == ``Fin || tn == ``Vector then return x
    -- a position is its byte offset (`p.offset`, `p.byteIdx`)
    if tn == ``String.Pos || tn == ``String.Slice.Pos || tn == ``String.Pos.Raw then return x
    if tn == ``Subtype then return x
    if tn == ``Char then return .prim "char_val" [x]
    if tn == ``Leanto.Nat53 then return .prim "n53_to_nat" [x]
    if tn == ``Leanto.Int53 then return .prim "i53_to_int" [x]
    if tn == ``Std.HashSet then return x
    -- `m.size`, inlined to the size field of the raw table
    if tn == ``Std.DHashMap.Raw && i == 0 then return .prim "map_size" [x]
    if tn == ``Prod then
      return .prim (if i == 0 then "prod_fst" else "prod_snd") [x]
    let info ← typeInfo tn
    let some (_, fields) := info.ctors.head? | throwError "internal: projection of `{tn}`"
    let some (some f) := fields[i]? | throwError "internal: projection {i} of `{tn}`"
    return .field x f
  | .erased => throwError "internal: erased value"
  | _ => throwError "internal: impure value"

partial def lowerLambda (ps : Array (Param .pure)) (body : Code .pure) (_ret : Ty) :
    FnM (List (String × Ty) × List Stmt) := do
  let (tps, vps) ← lowerParams ps
  unless tps.isEmpty do throwError "polymorphic local functions are not supported"
  let saved := (← get).jps
  modify fun s => { s with jps := [] }
  let b ← withReader (fun c => { c with inLambda := true }) (lowerCode body)
  modify fun s => { s with jps := saved }
  return (vps, b)

/-- Bind an alternative's fields; returns `(field, local)` pairs. -/
partial def bindAltParams (params : Array (Param .pure)) (fields : List (Option String)) :
    FnM (List (String × String)) := do
  let mut out := #[]
  for (p, f) in params.toList.zip fields do
    match f with
    | none => modify fun s => { s with erased := s.erased.insert p.fvarId }
    | some f =>
      if p.type.isErased then
        modify fun s => { s with erased := s.erased.insert p.fvarId }
      else
        out := out.push (f, ← bind p.fvarId p.binderName (← ty p.type))
  return out.toList

partial def lowerCases (cs : Cases .pure) : FnM (List Stmt) := do
  let d ← varOf cs.discr
  let alts := cs.alts
  let findAlt (c : Name) : Option (Array (Param .pure) × Code .pure) :=
    alts.findSome? fun | .alt n ps k _ => if n == c then some (ps, k) else none | _ => none
  let default? : Option (Code .pure) :=
    alts.findSome? fun | .default k => some k | _ => none
  let branch (c : Name) : FnM (List Stmt) := do
    match findAlt c, default? with
    | some (ps, k), _ =>
      for p in ps do modify fun s => { s with erased := s.erased.insert p.fvarId }
      lowerCode k
    | none, some k => lowerCode k
    | none, none => return [.unreachable_]
  let fieldsOf (c : Name) (fields : List (Option String)) : FnM (List (String × String) × List Stmt) := do
    match findAlt c with
    | some (ps, k) => return (← bindAltParams ps fields, ← lowerCode k)
    | none => match default? with
      | some k => return ([], ← lowerCode k)
      | none => return ([], [.unreachable_])
  match cs.typeName with
  | ``Bool => return [.if_ d (← branch ``Bool.true) (← branch ``Bool.false)]
  | ``Decidable =>
    -- `Decidable` is a structure `⟨decide, proof⟩`, a `Bool` at run time:
    -- its `decide` field is the value itself
    match findAlt ``Decidable.intro with
    | some (ps, k) =>
      for p in ps do
        if p.type.isErased then
          modify fun s => { s with erased := s.erased.insert p.fvarId }
        else
          let n ← nameOf cs.discr
          modify fun s => { s with names := s.names.insert p.fvarId n,
                                   tys := s.tys.insert p.fvarId .bool }
      lowerCode k
    | none => branch ``Decidable.intro
  | ``Subtype =>
    -- `⟨val, property⟩`: the value itself, the proof erased
    match findAlt ``Subtype.mk with
    | some (ps, k) =>
      let t ← tyOf cs.discr
      for p in ps do
        if p.type.isErased then
          modify fun s => { s with erased := s.erased.insert p.fvarId }
        else
          let n ← nameOf cs.discr
          modify fun s => { s with names := s.names.insert p.fvarId n, tys := s.tys.insert p.fvarId t }
      lowerCode k
    | none => branch ``Subtype.mk
  | ``Unit | ``PUnit => branch ``PUnit.unit
  | ``Nat =>
    let zero ← branch ``Nat.zero
    let succ ← match findAlt ``Nat.succ with
      | some (ps, k) =>
        let p := ps[0]!
        let n ← bind p.fvarId p.binderName .nat
        pure (.let_ n .nat (.prim "nat_sub" [d, .lit (.nat 1)]) :: (← lowerCode k))
      | none => branch ``Nat.succ
    return [.if_ (.prim "nat_eq" [d, .lit (.nat 0)]) zero succ]
  | ``Int =>
    -- `Int.ofNat n` for `d ≥ 0`, `Int.negSucc n` (= -n-1) below zero
    let side (c : Name) (val : IR.Expr) : FnM (List Stmt) := do
      match findAlt c with
      | some (ps, k) =>
        let p := ps[0]!
        let n ← bind p.fvarId p.binderName .nat
        let body ← lowerCode k
        return if (IR.countBlock none {} body).contains n then .let_ n .nat val :: body else body
      | none => branch c
    -- the payload is a `Nat`: convert, so the IR stays well-typed
    let nonNeg ← side ``Int.ofNat (.prim "int_to_nat" [d])
    let neg ← side ``Int.negSucc (.prim "int_to_nat" [.prim "int_sub" [.prim "int_neg" [d], .lit (.nat 1)]])
    return [.if_ (.prim "int_le" [.lit (.nat 0), d]) nonNeg neg]
  | ``Fin | ``Vector | ``String.Pos.Raw | ``String.Pos | ``String.Slice.Pos =>
    -- `Fin n` is its value, `Vector α n` its array, a string position its
    -- byte offset; the proof is erased
    let c := if cs.typeName == ``Vector then ``Vector.mk else cs.typeName ++ `mk
    let some (ps, k) := findAlt c | return (← branch c)
    let p := ps[0]!
    for q in ps.toList.drop 1 do modify fun s => { s with erased := s.erased.insert q.fvarId }
    let t ← ty p.type
    return .let_ (← bind p.fvarId p.binderName t) t d :: (← lowerCode k)
  | ``Array =>
    -- an `Array` is its `List` at run time
    let some (ps, k) := findAlt ``Array.mk | return (← branch ``Array.mk)
    let p := ps[0]!
    let t ← ty p.type
    return .let_ (← bind p.fvarId p.binderName t) t d :: (← lowerCode k)
  | ``Prod =>
    let some (ps, k) := findAlt ``Prod.mk | return (← branch ``Prod.mk)
    let mut out := #[]
    for (p, op) in ps.toList.zip ["prod_fst", "prod_snd"] do
      let t ← ty p.type
      out := out.push (← bind p.fvarId p.binderName t, t, op)
    let body ← lowerCode k
    -- only the halves the body reads (`fun (k, _) => …` binds both;
    -- TypeScript's `noUnusedLocals` rejects the other, TS6133)
    let used := IR.countBlock none {} body
    return (out.toList.filter (used.contains ·.1)).map (fun (n, t, op) => Stmt.let_ n t (.prim op [d])) ++ body
  | ``List | ``Option | ``Except =>
    let ctors : List (Name × List (Option String)) := match cs.typeName with
      | ``List => [(``List.nil, []), (``List.cons, [some "head", some "tail"])]
      | ``Option => [(``Option.none, []), (``Option.some, [some "val"])]
      | _ => [(``Except.error, [some "error"]), (``Except.ok, [some "ok"])]
    let mut arms := #[]
    for (c, fs) in ctors do
      -- in the `[]` arm the compiler may use the discriminant for `[]`
      -- (the accumulator of an inlined `splitOn`)
      let isNil := c == ``List.nil && !(← get).nils.contains cs.discr
      if isNil then modify fun s => { s with nils := s.nils.insert cs.discr }
      let (binds, body) ← fieldsOf c fs
      if isNil then modify fun s => { s with nils := s.nils.erase cs.discr }
      arms := arms.push (Arm.mk (c.getString!) binds body)
    return [.match_ d (← tyOf cs.discr) arms.toList none]
  | tn =>
    let info ← typeInfo tn
    if info.isStruct then
      let (c, fields) := info.ctors.head!
      let some (ps, k) := findAlt c | return (← branch c)
      let mut out := #[]
      for (p, f) in ps.toList.zip fields do
        match f with
        | some f =>
          if p.type.isErased then
            modify fun s => { s with erased := s.erased.insert p.fvarId }
          else
            let t ← ty p.type
            out := out.push (Stmt.let_ (← bind p.fvarId p.binderName t) t (.field d f))
        | none => modify fun s => { s with erased := s.erased.insert p.fvarId }
      return out.toList ++ (← lowerCode k)
    let mut arms := #[]
    for (c, fs) in info.ctors do
      if (findAlt c).isSome then
        let (binds, body) ← fieldsOf c fs
        arms := arms.push (Arm.mk (localBase (Name.mkSimple c.getString!)) binds body)
    let dflt ← match default? with
      | some k => some <$> lowerCode k
      | none => pure none
    return [.match_ d (← tyOf cs.discr) arms.toList dflt]

end

/-! ## Instance arguments of typed primitives

Instance arguments are built by `let`s before the call that uses them
(`let i := instOfNatNat 0; let z := Zero.ofOfNat0 Nat i; List.sum Nat … z xs`).
When every use of such a `let` is an instance argument of a typed primitive,
or another such `let`, it is dropped: some (`OfNat Nat n`) have no runtime
type at all. -/

structure InstScan where
  /-- `let`s whose type is a type class or a hash map internal, with the
  variables their value uses. -/
  classLets : Std.HashMap FVarId (Array FVarId) := {}
  /-- The type class ones. -/
  instLets : Std.HashSet FVarId := {}
  /-- Variables used other than as droppable instance arguments. -/
  uses : Std.HashSet FVarId := {}

partial def scanInsts (c : Code .pure) : StateRefT InstScan CoreM Unit := do
  let fvarsOf (args : Array (Arg .pure)) : Array FVarId :=
    args.filterMap fun | .fvar id => some id | _ => none
  let use (ids : Array FVarId) : StateRefT InstScan CoreM Unit :=
    modify fun s => { s with uses := ids.foldl (·.insert ·) s.uses }
  match c with
  | .let decl k =>
    let deps : Array FVarId := match decl.value with
      | .const _ _ args _ => fvarsOf args
      | .fvar f args => #[f] ++ fvarsOf args
      | .proj _ _ s _ => #[s]
      | _ => #[]
    let isInst := (← isClass? decl.type).isSome
    -- a builtin `BEq` read out of an order package: built natively, so the
    -- package is not needed
    let deps := if (nativeBEq? decl.type).isSome && ofOrderPackage decl.value then #[] else deps
    -- a fresh table (`Raw.mk 0 (Array.replicate …)`) needs none of its
    -- arguments; the wrappers around a table need it but not their instances
    let insts := (← get).instLets
    let deps := match decl.value with
      | .const ``Std.DHashMap.Raw.mk .. => #[]
      | .const n .. => if isHashOp n then deps.filter (!insts.contains ·) else deps
      | _ => deps
    -- the searchers and iterators a string pattern brings (`String.contains`
    -- with a `String`), kept only if something other than such a call uses them
    let patternMachinery := (decl.type.find? fun e => match e.constName? with
      | some c => c == ``Std.Iterator || c == ``Std.IteratorLoop || (`String.Slice.Pattern).isPrefixOf c
      | none => false).isSome
    -- a search or split (`String.find? s pat`) is a value, though its type
    -- (a split's iterator) mentions the machinery
    let isSearch := match decl.value with
      | .const n .. => (stringSearchFn? n).isSome
      | _ => false
    if isInst || isHashMapInternal decl.type || (patternMachinery && !isSearch) then
      modify fun s => { s with classLets := s.classLets.insert decl.fvarId deps,
                               instLets := if isInst then s.instLets.insert decl.fvarId else s.instLets }
    else
      match decl.value with
      | .const n _ args _ =>
        -- (every `Std.HashMap`/`HashSet` operation drops them, or is rejected
        -- with an error that names it)
        if let some (_, si, pi, ri) := stringPatternFn? n then
          -- the pattern's instances and iterators are not uses
          use (fvarsOf (([si, pi] ++ ri.toList).toArray.filterMap (args[·]?)))
        else if let some (_, _, pos) := stringSearchFn? n then
          use (fvarsOf (pos.toArray.filterMap (args[·]?)))
        else if splitIterOp? n args then
          -- `(s.split p).toList`: the iterator, not its instance
          use (fvarsOf ((args[3]?).toArray))
        else if (typedPrimOf? (← getEnv) n args).isSome || isHashOp n then
          -- instance arguments are not uses; the others are
          let insts := (← get).instLets
          use (deps.filter (!insts.contains ·))
        else use deps
      | _ => use deps
    scanInsts k
  | .fun decl k _ =>
    -- a local function is needed if something uses it (then so is what its
    -- body uses): the iterators a string pattern brings may be dropped
    let outer := (← get).uses
    modify fun s => { s with uses := {} }
    scanInsts decl.value
    let inner := (← get).uses
    modify fun s => { s with uses := outer,
                             classLets := s.classLets.insert decl.fvarId inner.toArray }
    scanInsts k
  | .jp decl k => scanInsts decl.value; scanInsts k
  | .jmp f args => use (#[f] ++ fvarsOf args)
  | .cases cs =>
    use #[cs.discr]
    for alt in cs.alts do scanInsts alt.getCode
  | .return x => use #[x]
  | _ => pure ()

/-- The values of the `let`s of `BEq` instances in `code`, with the instances
they use substituted (`instBEqProd α β _x.1 _x.2`): `tablePrim` checks the
instance a map operation is actually given (a local one, too). -/
partial def beqLets (code : Code .pure) : Std.HashMap FVarId Expr := Id.run do
  let mut m : Std.HashMap FVarId Expr := {}
  let mut todo := [code]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail
    match c with
    | .let decl k =>
      if decl.type.isAppOf ``BEq then
        let v := decl.value.toExpr.replace fun e => if e.isFVar then m[e.fvarId!]? else none
        m := m.insert decl.fvarId v
      todo := k :: todo
    | .fun decl k | .jp decl k => todo := decl.value :: k :: todo
    | .cases cs => todo := cs.alts.toList.map (·.getCode) ++ todo
    | _ => pure ()
  return m

/-- Instance `let`s of `code` that can be dropped. -/
def droppableInsts (code : Code .pure) : CoreM (Std.HashSet FVarId) := do
  let ((), s) ← (scanInsts code).run {}
  -- a class `let` that is needed makes its dependencies needed
  let mut needed := s.uses
  let mut changed := true
  while changed do
    changed := false
    for (v, deps) in s.classLets.toList do
      if needed.contains v then
        for d in deps do
          unless needed.contains d do
            needed := needed.insert d
            changed := true
  return s.classLets.fold (init := {}) fun acc v _ => if needed.contains v then acc else acc.insert v

/-- What `loopIndexVars` gathers from a function's code. -/
structure IdxScan where
  /-- The `USize` variables, but literals and `xs.usize`s (`shared`). -/
  usize : Std.HashSet FVarId := {}
  /-- Pairs of them that must have the same type. -/
  edges : Array (FVarId × FVarId) := #[]
  /-- Those passed as a loop's size or index. -/
  seeds : Array FVarId := #[]
  jps : Std.HashMap FVarId (Array (Param .pure)) := {}
  /-- The `let`s of a `USize` literal or of `xs.usize`. -/
  shared : Std.HashSet FVarId := {}
  /-- Every constant applied, with its arguments. -/
  calls : Array (Name × Array (Arg .pure)) := #[]
  /-- Variables used other than as a constant's argument or by a jump. -/
  other : Std.HashSet FVarId := {}

/-- The `USize` variables of a function that are the size and index of a
`for` loop over an array, which leanto keeps as `Nat`s (`FnState.natIdx`): the
parameters `sz` and `i` of `Array.forIn'Unsafe.loop` (the two before its
last, `b`), what is passed for them, and what is computed from them with
`USize` operations (`i + 1`, `i < sz`). The loop then reads the array with
a `Nat` index, as it did before `USize` was a `UInt64`; every other `USize`
(the user's) is a `UInt64`. Lean's compiler may share a literal or an
`xs.usize` between a loop and the user's code (`0` as the index and as a
`USize` loop state): a literal is one only where all its uses are the
loop's, else a `UInt64` (`FnState.usizeLits`, `usizeArrs` give the `Nat`
where the loop wants one). A loop index used as anything else is an
internal error, never a silent mismatch of the two types. `src` is the
function's Lean name. -/
partial def loopIndexVars (src : Name) (params : Array (Param .pure)) (code : Code .pure) :
    CoreM (Std.HashSet FVarId) := do
  let isUSize (e : Expr) : Bool := e.isConstOf ``USize
  let isIdxPos (size k : Nat) : Bool := size ≥ 3 && (k + 3 == size || k + 2 == size)
  let fvarsOf (args : Array (Arg .pure)) : List FVarId :=
    args.toList.filterMap fun | .fvar id => some id | _ => none
  let addPs (ps : Array (Param .pure)) : StateM IdxScan Unit := do
    let u := ps.foldl (init := (← get).usize) fun u p => if isUSize p.type then u.insert p.fvarId else u
    modify fun st => { st with usize := u }
  let rec scan (c : Code .pure) : StateM IdxScan Unit := do
    match c with
    | .let decl k =>
      let shared := (decl.value matches .lit (.usize _)) || (decl.value matches .const ``Array.usize ..)
      if shared then modify fun st => { st with shared := st.shared.insert decl.fvarId }
      else if isUSize decl.type then modify fun st => { st with usize := st.usize.insert decl.fvarId }
      let u := (← get).usize
      match decl.value with
      | .const n _ args _ =>
        modify fun st => { st with calls := st.calls.push (n, args) }
        if trustedUnsafe n then
          let ids := args.toList.zipIdx.filterMap fun (a, k) => match a with
            | .fvar id => if isIdxPos args.size k && u.contains id then some id else none
            | _ => none
          modify fun st => { st with seeds := st.seeds ++ ids.toArray }
        else if n.getRoot == `USize || n == ``instDecidableEqUSize then
          let vs := (fvarsOf args).filter u.contains ++ (if u.contains decl.fvarId then [decl.fvarId] else [])
          modify fun st => { st with edges := st.edges ++ (vs.zip (vs.drop 1)).toArray }
      | .fvar f args =>
        modify fun st => { st with other := (fvarsOf args).foldl (·.insert ·) (st.other.insert f) }
        if args.isEmpty && u.contains f && u.contains decl.fvarId then
          modify fun st => { st with edges := st.edges.push (f, decl.fvarId) }
      | .proj _ _ s _ => modify fun st => { st with other := st.other.insert s }
      | _ => pure ()
      scan k
    | .fun decl k => addPs decl.params; scan decl.value; scan k
    | .jp decl k =>
      addPs decl.params
      modify fun st => { st with jps := st.jps.insert decl.fvarId decl.params }
      scan decl.value; scan k
    | .jmp f args =>
      let st ← get
      for (p, a) in ((st.jps[f]?).getD #[]).toList.zip args.toList do
        if let .fvar id := a then
          if st.usize.contains p.fvarId && (st.usize.contains id || st.shared.contains id) then
            modify fun st => { st with edges := st.edges.push (p.fvarId, id) }
          else modify fun st => { st with other := st.other.insert id }
    | .cases cs =>
      modify fun st => { st with other := st.other.insert cs.discr }
      for alt in cs.alts do
        if let .alt _ ps _ := alt then addPs ps
        scan alt.getCode
    | .return id => modify fun st => { st with other := st.other.insert id }
    | _ => pure ()
  let ((), st) := (do addPs params; scan code : StateM IdxScan Unit).run {}
  let mut seeds := st.seeds
  if trustedUnsafe src then
    for (p, k) in params.toList.zipIdx do
      if isIdxPos params.size k then
        unless isUSize p.type do throwError "internal: `{src}` has no `USize` index"
        seeds := seeds.push p.fvarId
  if seeds.isEmpty && !st.calls.any (trustedUnsafe ·.1) then return {}
  let mut adj : Std.HashMap FVarId (Array FVarId) := {}
  for (a, b) in st.edges do
    adj := adj.insert a (((adj[a]?).getD #[]).push b) |>.insert b (((adj[b]?).getD #[]).push a)
  let mut idx : Std.HashSet FVarId := {}
  let mut todo := seeds
  while h : todo.size > 0 do
    let x := todo[todo.size - 1]
    todo := todo.pop
    if idx.contains x then continue
    idx := idx.insert x
    todo := todo ++ (adj[x]?).getD #[]
  -- each use of a variable, as the loop's (`true`) or not
  let mut uses : Array (FVarId × Bool) := #[]
  for (n, args) in st.calls do
    let onIdx := args.any fun | .fvar id => idx.contains id | _ => false
    for (a, k) in args.toList.zipIdx do
      if let .fvar id := a then
        let loop := if trustedUnsafe n then isIdxPos args.size k
          else onIdx && (n == ``Array.uget || n == ``USize.toNat || (loopIndexOps.lookup n).isSome)
        uses := uses.push (id, loop)
  for id in st.other do uses := uses.push (id, false)
  -- a shared `let` used only by the loop is the loop's
  let mut notLoop : Std.HashSet FVarId := {}
  for (id, loop) in uses do
    if !loop then notLoop := notLoop.insert id
  for id in st.shared do
    if !notLoop.contains id && uses.any (·.1 == id) then idx := idx.insert id
  -- every use of an index is one of the loop's own
  for (id, loop) in uses do
    if idx.contains id && !loop then
      throwError "internal: the index of a `for` loop over an array (a `USize`) is used as a value in `{src}`"
  return idx

/-- Whether `code` uses one of Lean's iterators (`Std.Iter`) other than
as the pieces of a `split` taken as a list (`(s.split p).toList`): a `for`
loop or fold over `s.split p` (which Lean inlines to the iterator's
internals), `(s.split p).map f`, `s.positions`, `s.chars`. -/
partial def usesIterator (code : Code .pure) : Bool :=
  let internal (n : Name) : Bool :=
    ((`String.Slice.SplitIterator).isPrefixOf n || (`String.Slice.SplitInclusiveIterator).isPrefixOf n) &&
      !(n.getString!.startsWith "inst")
  let iterTy (e : Expr) : Bool :=
    e.getAppFn.isConstOf ``Std.Iter || e.getAppFn.isConstOf ``Std.IterM
  match code with
  | .let decl k =>
    let bad := match decl.value with
      | .const n _ args _ =>
        internal n || (iterTy decl.type && (stringSearchFn? n).isNone) ||
          ((n == ``Std.Iter.toList || n == ``Std.Iter.toArray) && !splitIterOp? n args)
      | _ => iterTy decl.type
    bad || usesIterator k
  | .fun decl k | .jp decl k => usesIterator decl.value || usesIterator k
  | .cases cs => cs.alts.any (usesIterator ·.getCode)
  | _ => false

/-- What leanto says of a `partial def`, with the rewrites that make it a
definition Lean (and leanto) can use. -/
def partialMsg : String :=
  "`partial` (and `opaque`) definitions are not supported: Lean proves nothing about them, so no spec can hold of them. " ++
  "Recurse on a smaller argument (`xs` of `x :: xs`, `n` of `n + 1`: structural recursion); " ++
  "or keep the recursion and say what decreases, `termination_by <measure>` after the body " ++
  "(and `decreasing_by omega` or `decreasing_by simp_wf; omega` if Lean cannot see it decrease); " ++
  "or add a fuel parameter (`fuel : Nat`, one less on each call, a default result at `0`) " ++
  "and pass a bound from the caller"

/-- Lower one function from LCNF at `stage`. -/
def lowerFnAt (stage : Leanto.Lcnf.Stage) (n : Name) (exported : Bool)
    (inst : Option (Name × Array (Option Expr)) := none) : M FnDecl := do
  let src := match inst with | some (b, _) => b | none => n
  -- a `partial def f` is an `opaque f`, run by the unsafe `f._unsafe_rec`
  -- (every recursive definition has one, opaque or not). While `@[leanto]`
  -- is applied to it (the check at build time), `f._unsafe_rec` does not
  -- exist yet and `f`'s stored code is not the unsafe one: an opaque of the
  -- file being elaborated is a `partial def` (or an `opaque`, as unprovable)
  let env ← getEnv
  let partialDef := match env.find? src with
    | some (.opaqueInfo _) => (env.getModuleIdxFor? src).isNone || env.contains (src.str "_unsafe_rec")
    | _ => false
  if partialDef && !trustedUnsafe src then
    throwError partialMsg
  -- noncomputable library defs (`and`, `not`) need their `@[csimp]` replacement
  let native := (prims ++ intPrims ++ uintPrims).foldl (init := ({} : NameSet)) fun s (p, _) =>
    if isNoncomputable env p then s else s.insert p
  let some decl ← CompilerM.run (Leanto.Lcnf.getDecl? stage src native) | throwError "no LCNF for `{src}`"
  let .code code := decl.value | throwError "`{n}` is implemented natively (`@[extern]`); not supported"
  if decl.safe == false && !trustedUnsafe src then
    throwError "`unsafe` definitions are not supported: Lean does not check them, and proofs cannot see into them. Write it as an ordinary (safe) definition"
  let dropped ← droppableInsts code
  let natIdx ← loopIndexVars src decl.params code
  if usesIterator code then
    throwError "Lean's iterators (`Std.Iter`: `s.split p` in a `for` loop or a fold, `(s.split p).map f`, `s.positions`, `s.chars`, …) are not supported, except the pieces of a split as a list: take `(s.split p).toList` (or `toArray`) and loop over that, or `s.toList` for the characters"
  -- `plain`: no `Unrecurse` (and run with `noLoop`, no loops at all)
  let go (plain := false) : FnM (FnDecl × Std.HashMap String Ty) := do
    modify fun s => { s with erased := dropped.fold (·.insert ·) s.erased, orderFree := orderFreeLets code,
                             beqVals := beqLets code, natIdx }
    -- every hash table's keys, before anything else can fail (W1)
    checkTableKeys code
    -- an instance at types that mention its callers' type parameters
    -- (`instCall?`): those are type parameters of its own
    let mut extra := #[]
    let mut xtps := #[]
    if inst.isSome then
      for nm in ((← getThe State).instVars.find? n).getD #[] do
        let id ← mkFreshFVarId
        let x ← fresh nm
        modify fun s => { s with tyVars := s.tyVars.insert id x, tyVarNames := s.tyVarNames.insert id nm }
        extra := extra.push (Expr.fvar id)
        xtps := xtps.push x
    let key := ((inst.map (·.2)).getD #[]).map (·.map (·.instantiateRev extra))
    let (tps, vps) ← lowerParams decl.params key
    let ret ← ty (← LCNF.instantiateForall decl.type (decl.params.map (mkFVar ·.fvarId)))
    let body ← withReader (fun c => { c with selfParams := vps.map (·.1) }) (lowerCode code)
    let st ← get
    let body := Leanto.IR.inlineTemps st.temps (Leanto.IR.simpBool (Leanto.IR.inlineTemps st.temps body))
    let body := Leanto.IR.dropDead (Leanto.IR.mapExprs Leanto.IR.dropUnitStoresE body)
    let body := if st.loops then Leanto.IR.cursorize vps st.used [Stmt.loop body] else body
    let doc ← Lean.findDocString? (← getEnv) n
    let requires ← if exported then erasedRequirements n else pure []
    let f : FnDecl := { name := n, typeParams := tps ++ xtps.toList, params := vps, ret, body, source := ← sourceLoc? n, exported, doc, requires }
    -- non-tail self recursion: a loop with explicit stacks (Leanto/Unrecurse.lean)
    let tys := st.names.fold (init := ({} : Std.HashMap String Ty)) fun m id v =>
      match st.tys[id]? with | some t => m.insert v t | none => m
    if plain then return (f, tys)
    return ((Leanto.IR.unrecurse f tys).getD f, tys)
  let (f, tys) ← go.run { self := n, selfParams := [] } |>.run' {}
  -- A loop rebinds its parameters, so a lambda that captures one would see
  -- later values: keep such functions recursive.
  let captured := Leanto.IR.lambdaRefsBlock false {} f.body
  let (f, tys) ← if f.params.any (captured.contains ·.1) && f.body.any (· matches .loop _ | .var_ ..) then
    go.run { self := n, selfParams := [], noLoop := true } |>.run' {}
  -- Tail calls became a loop but other self calls remain (`if p x then x ::
  -- f xs else f xs`): lower it without the loop and let `Unrecurse` turn
  -- both kinds of call into one loop.
  else if f.body.any (· matches .loop _) && (Leanto.IR.selfCallsBlock n f.body).getD 0 > 0 then
    let (g, gtys) ← go.run { self := n, selfParams := [], noLoop := true } |>.run' {}
    -- keep it if `Unrecurse` took all of its self calls, else the first form
    pure <| if (Leanto.IR.selfCallsBlock n g.body).getD 1 == 0 then (g, gtys) else (f, tys)
  else
    pure (f, tys)
  -- the form without loops, for tree and mutual recursion (Leanto/Machine.lean)
  let plain ← if Leanto.IR.hasLoop f.body then
      go (plain := true) |>.run { self := n, selfParams := [], noLoop := true } |>.run' {}
    else pure (f, tys)
  modify fun s => { s with plain := s.plain.insert n (plain.1.body, plain.2) }
  return f


/-- An order-dependent `HashMap`/`HashSet` operation that the source of `n`
(for a compiler specialisation `f._at_.g.spec_N`: of `g`) calls. -/
def orderedOpIn? (n : Name) : CoreM (Option Name) := do
  let some v := ((← getEnv).find? ((specTarget? n).getD n)).bind (·.value?) | return none
  return v.getUsedConstants.find? fun c => mapOrdered.contains c || setOrdered.contains c

/-- When `n` fails to lower and calls an order-dependent map or set operation,
that operation is the reason, whatever internal shape it inlined to. -/
def orderedOpError (n : Name) (e : Exception) : M α := do
  let already := ((← e.toMessageData.toString).splitOn "depends on the order").length > 1
  if let some op ← orderedOpIn? n then
    if already then throw e
    throwError "`{op}` is not supported: its result depends on the order of the entries, which comes from Lean's hash table layout (not reproduced by the generated code). Keep a list of the keys alongside the map or set instead"
  throw e

/-- Does the source of `n` take a `Subarray` (`arr[a:b]`), which loops
iterate through `Std.Iter`? -/
def usesSubarray (n : Name) : CoreM Bool := do
  let some v := ((← getEnv).find? ((specTarget? n).getD n)).bind (·.value?) | return false
  return v.getUsedConstants.contains ``Array.toSubarray

/-- The user (non-`Init`/`Std`/`Lean`) declarations with `@[implemented_by
g]`, by `g`. -/
def userImplementedBy (env : Environment) : Std.HashMap Name Name := Id.run do
  let mut m := {}
  for i in [0:env.header.moduleNames.size] do
    let root := env.header.moduleNames[i]!.getRoot
    if root == `Init || root == `Std || root == `Lean || root == `Lake then continue
    for (f, g) in Compiler.implementedByAttr.ext.getModuleEntries env i do
      m := m.insert g f
  for (f, g) in (Compiler.implementedByAttr.ext.getState env).2 do
    m := m.insert g f
  return m

/-- The functions an IR body calls. -/
partial def irCalls (b : List Stmt) : Std.HashSet Name :=
  let rec e (acc : Std.HashSet Name) : IR.Expr → Std.HashSet Name
    | .call f as => as.foldl e (acc.insert f)
    | .prim _ as => as.foldl e acc
    | .apply f as => as.foldl e (e acc f)
    | .field x _ => e acc x
    | .construct _ _ as => as.foldl (fun a (_, x) => e a x) acc
    | .lambda _ _ b => blk acc b
    | .var _ | .lit _ => acc
  , blk (acc : Std.HashSet Name) (b : List Stmt) : Std.HashSet Name := b.foldl (init := acc) fun acc st =>
    match st with
    | .let_ _ _ x | .var_ _ _ x | .return_ x => e acc x
    | .assign ts => ts.foldl (fun a (_, x) => e a x) acc
    | .match_ x _ arms d =>
      let acc := arms.foldl (fun a arm => match arm with | .mk _ _ b => blk a b) (e acc x)
      match d with | some b => blk acc b | none => acc
    | .if_ c t f => blk (blk (e acc c) t) f
    | .loop b => blk acc b
    | .declare .. | .continue_ | .unreachable_ => acc
  blk {} b

/-- The stored LCNF is taken after `@[implemented_by]` replacement: a call
of a user `f` with `@[implemented_by g]` there is already a call of `g`,
whose behaviour Lean does not check against `f`'s (docs/design.md §3.6).
Reject it rather than translate `g` silently. Library ones (`Init`, `Std`)
are trusted, like the rest of the library's compiled code. -/
def checkStoredImplementedBy (f : FnDecl) : M FnDecl := do
  let targets := userImplementedBy (← getEnv)
  for g in irCalls f.body do
    if let some src := targets[g]? then
      throwError "`{src}` has `@[implemented_by {g}]`, which leanto does not support: Lean's stored code for `{f.name}` (used for do-blocks) already calls `{g}` instead of `{src}`, and nothing checks that the two agree. Remove the attribute, or keep the call out of exported code"
  return f

/-! ## What lowered code depends on

leanto lowers a function from its LCNF, which Lean computes from the
kernel definition; three things can make that code differ from the
definition that proofs are about, or make the definition itself unsound,
and all three are rejected before any LCNF is taken (docs/design.md §3.6):

* a `sorry` (`sorryAx`) anywhere in the definition or the declarations it
  uses, proofs included: `Nat53.mk (max53 + 1) (by sorry)` lowers to a
  value its type rules out;
* a user declaration with `@[implemented_by g]` reached by code (not by
  proofs): Lean runs `g`, proofs are about the declaration, and the stored
  LCNF may have `g` inlined where no call names it;
* a function replaced by a user `@[csimp]` lemma whose proof uses `sorryAx`
  or an axiom beyond the standard three: LCNF has the replacement.

Library declarations (`Init`, `Std`, `Lean`) are trusted and not walked:
none of them can use a user declaration. Kernel definitions are not
recursive (recursion is compiled to recursors or `WellFounded.fix`), so the
walk over what each one uses terminates and its answers can be cached. -/

/-- The user `@[csimp]` lemmas whose proof uses `sorryAx` or a non-standard
axiom: the function each replaces ↦ the lemma. -/
def badCSimps : M (NameMap Name) := do
  if let some m := (← get).badCSimp then return m
  let env ← getEnv
  let mut m : NameMap Name := {}
  for (f, e) in (Compiler.CSimp.ext.getState env).map.toList do
    if isUserModule env e.thmName then
      let axs ← collectAxioms e.thmName
      if axs.any (· ∉ [``propext, ``Classical.choice, ``Quot.sound]) then
        m := m.insert f e.thmName
  modify fun s => { s with badCSimp := some m }
  return m

/-- A replacement Lean generates itself (`T.ctorIdx` is implemented by
`T.ctorIdx._impl` for every inductive `T`): Lean's code, trusted like the
library's. A user's own `@[implemented_by g]` names a declaration they wrote. -/
def leanGenerated (g : Name) : Bool :=
  match g with
  | .str _ s => s.startsWith "_"
  | _ => true

/-- `taint` of `c` (see `Taint`), walking the user declarations it uses. -/
partial def taintOf (c : Name) : M Taint := do
  if let some t := (← get).taint[c]? then return t
  let env ← getEnv
  let bad ← badCSimps
  let mut t : Taint := {}
  if c == ``sorryAx then t := { sorry? := some [] }
  if let some lem := bad.find? c then t := { t with csimp? := some [lem] }
  if isUserModule env c then
    if let some g := Compiler.implementedByAttr.getParam? env c then
      if !leanGenerated g then t := { t with impl? := some [] }
    if let some ci := env.find? c then
      -- proofs are erased: only `sorry` matters in a theorem
      let code := !(ci matches .thmInfo _)
      let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      for d in deps do
        if d == c then continue
        let td ← taintOf d
        if t.sorry?.isNone then t := { t with sorry? := td.sorry?.map (d :: ·) }
        if code then
          if t.impl?.isNone then t := { t with impl? := td.impl?.map (d :: ·) }
          if t.csimp?.isNone then t := { t with csimp? := td.csimp?.map (d :: ·) }
  modify fun s => { s with taint := s.taint.insert c t }
  return t

/-- Reject `n` (before taking its LCNF) when its definition depends on
`sorryAx`, reaches a user `@[implemented_by]`, or uses a function replaced
by an unproved user `@[csimp]` lemma. -/
def checkTrusted (n : Name) : M Unit := do
  let env ← getEnv
  let src := (specTarget? n).getD n
  let some ci := env.find? src | return
  let chain (p : List Name) : String :=
    if p.isEmpty then "" else s!" (through {", ".intercalate (p.map (s!"`{·}`"))})"
  if isUserModule env src then
    let t ← taintOf src
    if let some p := t.sorry? then
      throwError "`{src}` depends on `sorryAx`{chain p.dropLast}: a `sorry`, even in a proof, is not supported in exported code and its dependencies (the generated code would compute values that the types rule out). Prove it, or keep it out of exported code"
    if let some p := t.impl? then
      let f := p.getLast?.getD src
      let g := (Compiler.implementedByAttr.getParam? env f).getD .anonymous
      throwError "`{f}` has `@[implemented_by {g}]`{chain p.dropLast}, which leanto does not support: Lean runs `{g}`, proofs are about `{f}`, and nothing checks that the two agree (Lean's stored code may even have `{g}` inlined). Remove the attribute, or keep `{f}` out of exported code"
    if let some p := t.csimp? then
      let lem := p.getLast?.getD .anonymous
      let rest := p.dropLast
      throwError "`{rest.getLast?.getD src}` is replaced in compiled code by the `@[csimp]` lemma `{lem}`, whose proof uses `sorryAx` or a non-standard axiom{chain rest.dropLast}: the replacement is not known to agree with the definition. Prove the lemma with the standard axioms, or remove `@[csimp]`"
  else
    -- library code: only the user `@[csimp]` replacements in its body
    let bad ← badCSimps
    for d in ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
      if let some lem := bad.find? d then
        throwError "`{d}` is replaced in compiled code by the `@[csimp]` lemma `{lem}`, whose proof uses `sorryAx` or a non-standard axiom: the replacement is not known to agree with the definition. Prove the lemma with the standard axioms, or remove `@[csimp]`"

/-- Lower one function. The `early` LCNF keeps calls readable; when it fails
to lower (do-blocks: monad dictionaries over `Type → Type`), fall back to the
LCNF Lean stored after its own inlining and specialisation, where `bind`,
`pure` and `forIn` are gone. Compiler specialisations exist only there. -/
def lowerFn (n : Name) (exported : Bool) : M FnDecl := do
  let inst := (← get).insts.find? n
  let src := match inst with | some (b, _) => b | none => n
  checkTrusted src
  if ((← getEnv).find? src).isNone then
    let saved ← get
    try return ← checkStoredImplementedBy (← lowerFnAt .stored n exported inst)
    catch e => set saved; orderedOpError n e
  let saved ← get
  try lowerFnAt .early n exported inst
  catch e =>
    set saved
    -- (a map key whose `BEq` is not equality by value: the stored LCNF hides
    -- the instance in specialisations, so it would not see it)
    if ← isKeyBEqError e then throw e
    try checkStoredImplementedBy (← lowerFnAt .stored n exported inst)
    catch e2 =>
      set saved
      -- the early LCNF still has monad and order instances (`Id.instMonad`,
      -- `instLinearOrderPackage`), which do not lower; the stored one's error
      -- then names the operation that actually blocks
      if ← usesSubarray n then
        throwError "`for` over a `Subarray` (`arr[a:b]`) is not supported yet: loop over `arr.extract a b` instead"
      let m ← e.toMessageData.toString
      let m2 ← e2.toMessageData.toString
      -- (`checkStoredImplementedBy`: the reason, whatever the early LCNF said)
      if (m2.splitOn "@[implemented_by").length > 1 then throw e2
      if (m.splitOn "types as values").length > 1 && (m2.splitOn "types as values").length == 1 then
        orderedOpError n e2
      orderedOpError n e

/-- The module that defines `n`. -/
partial def moduleOf (env : Environment) (n : Name) : Name :=
  match n with
  -- `f.loop` and `f.rec` (Leanto/Machine.lean) are where `f` is
  | .str p s =>
    if (s == "loop" || s == "rec") && (env.find? n).isNone then moduleOf env p else byName
  | _ => byName
where
  byName : Name :=
    match specTarget? n with
    | some g => moduleOf env g
    | none =>
      match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none =>
        -- a function leanto added (`ctorChecks`: `T.<field>_ok`): its type's
        match n with
        | .str p _ => if !p.isAnonymous && (env.getModuleIdxFor? p).isSome then moduleOf env p else env.mainModule
        | _ => env.mainModule

/-- An error's message on one line per paragraph (no wrapping at 120 columns). -/
def errorText (e : Exception) : CoreM String := do
  return (← e.toMessageData.format).pretty 100000

/-- Lower the queued functions from index `start` on (and what they queue). -/
def drainQueue (start : Nat) (exported : Name → Bool) : M Unit := do
  let env ← getEnv
  let mut i := start
  while i < (← get).fnQueue.size do
    let n := (← get).fnQueue[i]!
    i := i + 1
    try
      let f ← lowerFn n (exported n)
      modify fun s => { s with fns := s.fns.push f }
    catch e =>
      let msg ← errorText e
      -- inside library code, point at the user declaration that needed it
      let mut via := #[]
      let mut cur := n
      while !isUserModule env cur do
        let some u := (← get).usedBy.find? cur | break
        via := via.push u
        cur := u
      let loc ← sourceLoc? cur
      modify fun s => { s with errors := s.errors.push { decl := n, msg, loc, via := via.toList } }


/-- Lower `roots` (types and functions) and every function they reach, collecting
errors in the state. Functions already in `fnSeen` are skipped. -/
def lowerRoots (roots : Array Name) (exported : Name → Bool) : M Unit := do
  let env ← getEnv
  -- (only what these roots queue: an earlier call lowered the rest)
  let start := (← get).fnQueue.size
  for n in roots do
    match env.find? n with
    | some (.inductInfo _) =>
      try lowerTy.ensureType n
      catch e =>
        let msg ← errorText e
        modify fun s => { s with errors := s.errors.push { decl := n, msg, loc := none } }
    | _ => ensureFn n
  drainQueue start exported

/-- Lower the functions deciding the invariants of the lowered types
(`ctorChecks`). One that cannot be lowered is no error of the program: its
type's codec cannot check it (`IR.codecErrors`), and nothing it queued is kept. -/
def lowerChecks : M Unit := do
  for n in (← get).typeOrder do
    let some info := (← get).types[n]? | continue
    if info.invariants.isEmpty then continue
    let mut invs := []
    for inv in info.invariants do
      let .ok (f, _) := inv.check | invs := invs ++ [inv]; continue
      let saved ← get
      ensureFn f
      drainQueue saved.fnQueue.size (fun _ => false)
      if let some e := (← get).errors[saved.errors.size]? then
        set saved
        invs := invs ++ [{ inv with check := .error s!"leanto cannot translate `decide` of it: {e.msg}" }]
      else
        invs := invs ++ [inv]
    modify fun s => { s with types := s.types.insert n { info with invariants := invs } }

/-- Strongly connected components of a graph on `0 … n-1` (Tarjan), each in
increasing order. -/
partial def sccs (n : Nat) (succ : Nat → List Nat) : Array (Array Nat) := Id.run do
  let mut index : Array (Option Nat) := Array.replicate n none
  let mut low : Array Nat := Array.replicate n 0
  let mut onStack : Array Bool := Array.replicate n false
  let mut stack : Array Nat := #[]
  let mut out : Array (Array Nat) := #[]
  let mut next := 0
  for root in [0:n] do
    if index[root]!.isSome then continue
    -- an explicit stack of (node, successors left)
    let mut work : Array (Nat × List Nat) := #[(root, succ root)]
    index := index.set! root (some next); low := low.set! root next; next := next + 1
    stack := stack.push root; onStack := onStack.set! root true
    while !work.isEmpty do
      let (v, todo) := work.back!
      match todo with
      | w :: rest =>
        work := work.pop.push (v, rest)
        match index[w]! with
        | none =>
          index := index.set! w (some next); low := low.set! w next; next := next + 1
          stack := stack.push w; onStack := onStack.set! w true
          work := work.push (w, succ w)
        | some iw => if onStack[w]! then low := low.set! v (min low[v]! iw)
      | [] =>
        work := work.pop
        if let some (u, _) := work.back? then low := low.set! u (min low[u]! low[v]!)
        if low[v]! == index[v]!.get! then
          let mut comp := #[]
          let mut done := false
          while !done do
            let w := stack.back!
            stack := stack.pop
            onStack := onStack.set! w false
            comp := comp.push w
            done := w == v
          out := out.push (comp.qsort (· < ·))
  return out

/-- Tree and mutual recursion as loops (Leanto/Machine.lean): each group of
functions that call one another, when it may recurse deeply. -/
def machinePass : M Unit := do
  let s ← get
  let fns := s.fns
  let idx : Std.HashMap Name Nat := fns.zipIdx.foldl (fun m (f, i) => m.insert f.name i) {}
  let plainOf (f : IR.FnDecl) : List IR.Stmt × Std.HashMap String Ty :=
    (s.plain[f.name]?).getD (f.body, {})
  let succ (i : Nat) : List Nat :=
    ((irCalls (plainOf fns[i]!).1).toList.filterMap (idx[·]?)).mergeSort (· ≤ ·)
  -- types that contain themselves (through fields, lists, options …)
  let fieldNames (n : Name) : List Name :=
    match s.types[n]? with | some t => t.decl.fieldTys.flatMap IR.Ty.names | none => []
  let recursive (n : Name) : Bool := Id.run do
    let mut seen : NameSet := {}
    let mut todo := fieldNames n
    while !todo.isEmpty do
      let m := todo.head!
      todo := todo.tail!
      if m == n then return true
      if seen.contains m then continue
      seen := seen.insert m
      todo := fieldNames m ++ todo
    return false
  let mayBeDeep (f : IR.FnDecl) : Bool := f.params.any fun (_, t) => t.names.any recursive
  let mut out := fns
  let mut extra : Array IR.FnDecl := #[]
  for comp in sccs fns.size succ do
    let group := comp.map (fns[·]!)
    let isM (g : Name) := group.any (·.name == g)
    let take ← match comp.toList with
      | [i] =>
        let f := fns[i]!
        let (plain, _) := plainOf f
        -- still calling itself after `Unrecurse` (a lambda's call keeps it, below)
        if (IR.selfCallsBlock f.name f.body).getD 1 == 0 || !(succ i).contains i then pure false
        else
          -- tree recursion only over a recursive type: over numbers alone
          -- (`fib`) it is exponential, so never deep
          pure ((IR.Machine.pathCalls isM plain).getD 0 ≤ 1 || mayBeDeep f)
      | _ => pure true
    if !take then continue
    let members := group.map fun f =>
      let (body, tys) := plainOf f
      ({ name := f.name, typeParams := f.typeParams, params := f.params, ret := f.ret, body, tys } : IR.Machine.Member)
    if let some outs := IR.Machine.transform members then
      for (i, o) in comp.toList.zip outs.toList do
        let f := out[i]!
        out := out.set! i { f with body := o.body }
        if let some (loop, depth, recBody) := o.hybrid then
          extra := extra.push { f with name := f.name.str "loop", body := loop, exported := false }
          extra := extra.push { f with name := f.name.str "rec", body := recBody, exported := false,
                                       params := f.params ++ [(depth, .index)] }
  set { (← get) with fns := out ++ extra }

mutual
partial def callsExpr (acc : NameSet) : IR.Expr → NameSet
  | .call g as => as.foldl callsExpr (acc.insert g)
  | .prim _ as => as.foldl callsExpr acc
  | .apply f as => as.foldl callsExpr (callsExpr acc f)
  | .field e _ => callsExpr acc e
  | .construct _ _ as => as.foldl (fun a (_, e) => callsExpr a e) acc
  | .lambda _ _ b => callsBlock acc b
  | _ => acc

partial def callsBlock (acc : NameSet) (b : List IR.Stmt) : NameSet :=
  b.foldl (init := acc) fun acc st => match st with
    | .let_ _ _ e | .var_ _ _ e | .return_ e => callsExpr acc e
    | .assign ts => ts.foldl (fun a (_, e) => callsExpr a e) acc
    | .match_ sc _ arms d =>
      let acc := arms.foldl (fun a (.mk _ _ b) => callsBlock a b) (callsExpr acc sc)
      match d with | some b => callsBlock acc b | none => acc
    | .if_ c t e => callsBlock (callsBlock (callsExpr acc c) t) e
    | .loop b => callsBlock acc b
    | _ => acc
end

/-- The functions of `fns` that an exported one (`root`) reaches by calls. -/
def reachableFns (root : Name → Bool) (fns : Array IR.FnDecl) : Array IR.FnDecl := Id.run do
  let byName : Std.HashMap Name IR.FnDecl := fns.foldl (fun m f => m.insert f.name f) {}
  let mut seen : NameSet := {}
  let mut todo := (fns.filter (root ·.name)).toList.map (·.name)
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some f := byName[n]? then
      todo := (callsBlock {} f.body).toList ++ todo
  return fns.filter (seen.contains ·.name)

/-- Calls of the functions `fs` (each `a == b` on an enum) as `enum_eq`. -/
partial def inlineEnumEq (fs : NameSet) : IR.Expr → IR.Expr
  | .call g [a, b] =>
    if fs.contains g then .prim "enum_eq" [inlineEnumEq fs a, inlineEnumEq fs b]
    else .call g [inlineEnumEq fs a, inlineEnumEq fs b]
  | .call g as => .call g (as.map (inlineEnumEq fs))
  | .prim op as => .prim op (as.map (inlineEnumEq fs))
  | .apply f as => .apply (inlineEnumEq fs f) (as.map (inlineEnumEq fs))
  | .field e x => .field (inlineEnumEq fs e) x
  | .construct ty c as => .construct ty c (as.map fun (n, e) => (n, inlineEnumEq fs e))
  | .lambda ps r b => .lambda ps r (IR.mapExprs (inlineEnumEq fs) b)
  | e => e

/-! ### Small library functions, inlined

A library function whose body is one expression, without structure values
and whose lambdas name none of its type parameters (`Char.isDigit`, `bne`, `Nat.cast`, `instInhabitedNat`, most `Leanto.Impl`
string helpers) is substituted where it is called, so the `Lean` module keeps
only the library code that needs a body of its own. An argument is
substituted when it is a variable or a literal, or when the body uses its
parameter once (every IR expression is pure, so only the amount of work could
change). A few library definitions are also used by what they are:
`instBEqOfDecidableEq d` compares with `d` (and a field of a structure value
is that value), `Nat.cast` through `instNatCastInt`
is `Int.ofNat`, and `Ordering.isLT` and its siblings compare with a
constructor. -/

/-- Uses of `x` in `e`; a lambda counts as many. -/
partial def usesIn (x : String) : IR.Expr → Nat
  | .var n => if n == x then 1 else 0
  | .lit _ => 0
  | .call _ as | .prim _ as => as.foldl (· + usesIn x ·) 0
  | .apply f as => as.foldl (· + usesIn x ·) (usesIn x f)
  | .field e _ => usesIn x e
  | .construct _ _ as => as.foldl (fun n (_, e) => n + usesIn x e) 0
  | .lambda .. => 2

mutual
/-- The names bound inside `e` (lambda parameters and their locals) and the
types its lambdas spell out, or `none` if `e` builds a structure value (whose
type arguments a printer takes from where it is used). -/
partial def innerScope (e : IR.Expr) (acc : List String × List IR.Ty) :
    Option (List String × List IR.Ty) :=
  match e with
  | .lambda ps r b =>
    innerScopeBlock b ((ps.map (·.1)) ++ (IR.boundIn b).toList ++ acc.1, (r :: ps.map (·.2)) ++ acc.2)
  | .call _ as | .prim _ as => as.foldlM (fun a x => innerScope x a) acc
  | .apply f as => do as.foldlM (fun a x => innerScope x a) (← innerScope f acc)
  | .field e _ => innerScope e acc
  | .construct _ _ as => if as.isEmpty then some acc else none
  | _ => some acc

partial def innerScopeBlock (b : List IR.Stmt) (acc : List String × List IR.Ty) :
    Option (List String × List IR.Ty) :=
  b.foldlM (init := acc) fun acc st => match st with
    | .let_ _ t e | .var_ _ t e => innerScope e (acc.1, t :: acc.2)
    | .declare _ t => some (acc.1, t :: acc.2)
    | .return_ e => innerScope e acc
    | .assign ts => ts.foldlM (fun a (_, e) => innerScope e a) acc
    | .match_ sc _ arms d => do
      let acc ← innerScope sc acc
      let acc ← arms.foldlM (fun a (.mk _ _ b) => innerScopeBlock b a) acc
      match d with | some b => innerScopeBlock b acc | none => some acc
    | .if_ c t e => do innerScopeBlock e (← innerScopeBlock t (← innerScope c acc))
    | .loop b => innerScopeBlock b acc
    | _ => some acc
end

/-- Whether `e` has a lambda. -/
partial def hasLambda : IR.Expr → Bool
  | .lambda .. => true
  | .call _ as | .prim _ as => as.any hasLambda
  | .apply f as => hasLambda f || as.any hasLambda
  | .field e _ => hasLambda e
  | .construct _ _ as => as.any (hasLambda ·.2)
  | _ => false

/-- The variables `e` mentions. -/
def varsOf (e : IR.Expr) : List String := (IR.countExpr none {} e).toList.map (·.1)

/-- The body `e` of a function with parameters `ps`, applied to `as`: when
nothing `e` binds inside is a parameter or a variable of an argument (no
capture), and each argument is an atom or its parameter is used once (a use
inside a lambda counts as many). Gives the names `e` binds inside and the
substitution. -/
def betaReduce? (ps : List String) (e : IR.Expr) (as : List IR.Expr) :
    Option (List String × Std.HashMap String IR.Expr) := do
  let atom : IR.Expr → Bool := fun | .var _ | .lit _ => true | _ => false
  unless ps.length == as.length && (ps.zip as).all (fun (p, a) => atom a || usesIn p e == 1) do none
  let (bound, _) ← innerScope e ([], [])
  if !bound.isEmpty then
    let outer := ps ++ as.flatMap varsOf
    if bound.any outer.contains then none
  some (bound, (ps.zip as).foldl (fun m (p, a) => m.insert p a) {})

mutual
/-- `IR.mapExprs` in a monad. -/
partial def mapExprsM {m : Type → Type} [Monad m] (f : IR.Expr → m IR.Expr) :
    List IR.Stmt → m (List IR.Stmt)
  | [] => return []
  | st :: rest => return (← mapStmtM f st) :: (← mapExprsM f rest)

partial def mapStmtM {m : Type → Type} [Monad m] (f : IR.Expr → m IR.Expr) : IR.Stmt → m IR.Stmt
  | .let_ n t e => return .let_ n t (← f e)
  | .var_ n t e => return .var_ n t (← f e)
  | .assign ts => return .assign (← ts.mapM fun (n, e) => do return (n, ← f e))
  | .match_ sc t arms d => do
    let arms ← arms.mapM fun | .mk c bs b => do return IR.Arm.mk c bs (← mapExprsM f b)
    let d ← match d with | some b => some <$> mapExprsM f b | none => pure none
    return .match_ (← f sc) t arms d
  | .if_ c t e => do return .if_ (← f c) (← mapExprsM f t) (← mapExprsM f e)
  | .loop b => return .loop (← mapExprsM f b)
  | .return_ e => return .return_ (← f e)
  | st => return st
end

/-- Inlining in one function, whose local names are the state: every name
stays bound once in a function, as LCNF made it (the printers rely on it). -/
abbrev InlM := StateM (Std.HashSet String)

/-- `e` substituted by `m`, the names it binds inside (`bound`) renamed to
ones the function does not use yet. -/
def instantiate (e : IR.Expr) (bound : List String) (m : Std.HashMap String IR.Expr) : InlM IR.Expr := do
  let mut r : Std.HashMap String String := {}
  for n in bound.eraseDups do
    let mut k := 1
    while (← get).contains s!"{n}_{k}" do k := k + 1
    modify (·.insert s!"{n}_{k}")
    r := r.insert n s!"{n}_{k}"
  let e := if r.isEmpty then e else IR.renameExpr (fun x => r.getD x x) e
  return IR.substExpr {} m e

/-- `Ordering.isLT` and its siblings: `(constructor, negated)`. -/
def orderingTests : List (Name × String × Bool) :=
  [(``Ordering.isLT, "lt", false), (``Ordering.isEq, "eq", false), (``Ordering.isGT, "gt", false),
   (``Ordering.isLE, "gt", true), (``Ordering.isGE, "lt", true), (``Ordering.isNe, "eq", true)]

/-- Inline the library functions `tbl` (parameters and body) in `e`.
`natCastInt` holds the variables bound to `instNatCastInt`. -/
partial def inlineLib (tbl : Std.HashMap Name (List String × IR.Expr))
    (natCastInt : Std.HashSet String) (fuel : Nat) (e : IR.Expr) : InlM IR.Expr := do
  let go := inlineLib tbl natCastInt fuel
  let reduced (r : Option (List String × Std.HashMap String IR.Expr)) (body : IR.Expr) (e : IR.Expr) :
      InlM IR.Expr := do
    match r with
    | some (bound, m) =>
      let r ← instantiate body bound m
      if fuel == 0 then return r else inlineLib tbl natCastInt (fuel - 1) r
    | none => return e
  let again (e : IR.Expr) : InlM IR.Expr :=
    match e with
    | .call g as =>
      match tbl[g]? with
      | some (ps, body) => reduced (betaReduce? ps body as) body e
      | none => return e
    | e => return e
  let root (e : IR.Expr) : InlM IR.Expr :=
    match e with
    | .call ``Nat.cast [inst, x] =>
      match inst with
      | .call ``instNatCastInt [] => return .prim "int_of_nat" [x]
      | .var v => if natCastInt.contains v then return .prim "int_of_nat" [x] else again e
      | _ => again e
    | .call g [o] =>
      match orderingTests.find? (·.1 == g) with
      | some (_, c, neg) =>
        let t := IR.Expr.prim "enum_eq" [o, .construct ``Ordering c []]
        return if neg then .prim "bool_not" [t] else t
      | none => again e
    | .field (.call ``instBEqOfDecidableEq [d]) "beq" => return d
    -- a field of a dictionary built in place (`BEq.mk fun a b => a == b`)
    | .field (.construct t c fs) f => return (fs.lookup f).getD (.field (.construct t c fs) f)
    | .apply (.lambda ps _ [.return_ b]) as => reduced (betaReduce? (ps.map (·.1)) b as) b e
    | e => again e
  match e with
  | .call g as => root (.call g (← as.mapM go))
  | .prim op as => return IR.peephole op (← as.mapM go)
  | .apply f as => root (.apply (← go f) (← as.mapM go))
  | .field x f => root (.field (← go x) f)
  | .construct t c as => return .construct t c (← as.mapM fun (n, x) => do return (n, ← go x))
  | .lambda ps r b => return .lambda ps r (← mapExprsM go b)
  | e => return e

/-- The variables of `b` bound to `instNatCastInt`. -/
partial def natCastIntLets (b : List IR.Stmt) (acc : Std.HashSet String := {}) : Std.HashSet String :=
  b.foldl (init := acc) fun acc st => match st with
    | .let_ n _ (.call ``instNatCastInt []) => acc.insert n
    | .let_ _ _ (.lambda _ _ lb) => natCastIntLets lb acc
    | .match_ _ _ arms d =>
      let acc := arms.foldl (fun a (.mk _ _ b) => natCastIntLets b a) acc
      match d with | some b => natCastIntLets b acc | none => acc
    | .if_ _ t e => natCastIntLets e (natCastIntLets t acc)
    | .loop b => natCastIntLets b acc
    | _ => acc

/-- Inline the small library functions (`isLib`) of `fns` everywhere. -/
def inlineSmallLib (isLib : Name → Bool) (fns : Array IR.FnDecl) : Array IR.FnDecl := Id.run do
  let mut fns := fns
  for _ in [0:4] do
    let tbl : Std.HashMap Name (List String × IR.Expr) := fns.foldl (init := {}) fun acc f =>
      match f.body with
      | [.return_ e] =>
        -- not when it calls a private library function: Python's
        -- `_private_…` names cannot be used from another module
        let calls := callsExpr {} e
        -- its lambdas' types must not name its type parameters, which mean
        -- something else where it is called
        let concrete := match innerScope e ([], []) with
          | some (_, tys) => tys.all fun t => f.typeParams.all fun v => !t.mentions v
          | none => false
        if isLib f.name && !f.exported && concrete && !calls.contains f.name &&
            !calls.toList.any isPrivateName then
          acc.insert f.name (f.params.map (·.1), e)
        else acc
      | _ => acc
    fns := fns.map fun f =>
      let nci := natCastIntLets f.body
      let names := IR.localsOfBlock (f.params.map (·.1)).toArray f.body
      let body := (mapExprsM (inlineLib tbl nci 8) f.body).run' (Std.HashSet.ofArray names)
      { f with body := IR.dropDead body }
  return fns

/-- The module a declaration is generated into: its own Lean module, or
`Lean`, one module for everything from Lean's library (`Init`, `Std`, `Lean`)
and leanto's own helpers (`Leanto`), rather than one file per library module. -/
def libraryModule (env : Environment) (n : Name) : Name :=
  let m := moduleOf env n
  if [`Init, `Std, `Lean, `Leanto].contains m.getRoot then `Lean else m

/-! ## Host traits of user types (Rust, audit/rs R8)

The Rust backend derives `PartialEq`, `Ord` and `Hash` field by field. A Lean
type with a hand-written `BEq`, `Ord` or `Hashable` instance means something
else by `==`, `compare` and `hash`: for each generated user type, find its
instances, tell derived ones from hand-written ones, and lower the
hand-written ones so that the Rust backend implements the traits by calling
them (`IR.Module.traitImpls`). -/

def stripLambdas : Expr → Expr
  | .lam _ _ b _ => stripLambdas b
  | e => e

/-- Is `inst`, an instance of a class at a user type, what `deriving` built,
or a library instance (`instBEqOfDecidableEq`, from `deriving DecidableEq`)?
A deriving handler puts the body in an auxiliary function named after the
instance (`instBEqT.beq`; `beqT✝` in older Lean) whose parameters have
hygienic names; a hand-written instance's field is a lambda, a user
function, or another instance. -/
def isDerivedInstance (env : Environment) (inst : Expr) : Bool := Id.run do
  let some c := inst.getAppFn.constName? | return false
  if !isUserModule env c then return true
  let some v := (env.find? c).bind (·.value?) | return false
  let some aux := (stripLambdas v).getAppArgs.back?.bind (·.getAppFn.constName?) | return false
  if aux.hasMacroScopes then return true
  if aux.getPrefix != c then return false
  match (env.find? aux).bind (·.value?) with
  | some (.lam x _ _ _) => x.hasMacroScopes
  | some _ => true  -- `instInhabitedT.default`: a value
  -- a `partial` body with no value: the handlers' code for recursive and
  -- mutual types (`instOrdT.ord`, `instBEqT.beq_1`)
  | none => true

/-- The classes host traits follow, with the names `IR.Module.traitImpls` uses. -/
def traitClasses : List (Name × String) :=
  [(``BEq, "BEq"), (``Ord, "Ord"), (``Hashable, "Hashable"), (``Inhabited, "Inhabited")]

/-- The user (not derived) instances of the classes of `traitClasses` at a
generic user type, by (type, class): found by their declared types, since
`synthInstance` needs the type's arguments. -/
def genericUserInstances : MetaM (Std.HashMap (Name × Name) Name) := do
  let env ← getEnv
  let mut out := {}
  for (n, _) in (Meta.instanceExtension.getState env).instanceNames.toList do
    if !isUserModule env n then continue
    let some ci := env.find? n | continue
    let concl ← Meta.forallTelescopeReducing ci.type fun _ b => pure b
    let some (cls, _) := traitClasses.find? (concl.isAppOfArity ·.1 1) | continue
    let some t := concl.appArg!.getAppFn.constName? | continue
    if !isDerivedInstance env (mkConst n) then out := out.insert (t, cls) n
  return out

/-- How each user type in `types` gets its host traits (`IR.Module.traitImpls`),
lowering the hand-written instances it calls (one that does not lower is not
called, and its trait is left out).

* `BEq`: hand-written and not equality by value (`nonValueBEq?`): `PartialEq`
  calls it.
* `Ord`: hand-written, or derived over a hand-written `BEq`: `Ord` calls it
  when a `Std.LawfulBEqOrd` instance (or `Std.LawfulEqOrd`, with `LawfulBEq`
  if `BEq` is hand-written) proves `compare` agrees with `==`, as Rust's
  `Ord` must; otherwise there is no `Ord` (`(t, "Ord", none)`) and
  `(t, "Compare", some f)` gives the host Lean's `compare` as a function.
  With a hand-written `BEq` and no `Ord`, no `Ord`.
* `Hashable`: only with a hand-written `BEq` (with a structural `==`, the
  derived `Hash` agrees with it, which is all `Hash` promises): a
  hand-written one is called, none means no `Hash`.
* `Inhabited`: hand-written: `Default` returns its value.

Generic types (whose instances take their parameters' instances) leave out
every trait a hand-written instance would define. -/
def traitImpls (types : List Name) (exported : Name → Bool) :
    M (List (Name × String × Option Name)) := do
  let env ← getEnv
  let generic ← Meta.MetaM.run' genericUserInstances
  let mut out := []
  for t in types do
    if !isUserModule env t || isClass env t then continue
    let some (.inductInfo iv) := env.find? t | continue
    if iv.numIndices != 0 then continue
    if iv.numParams != 0 then
      let user (c : Name) := generic.contains (t, c)
      if user ``BEq then out := out ++ [(t, "BEq", none)]
      if user ``Ord then out := out ++ [(t, "Ord", none)]
      if user ``Hashable then out := out ++ [(t, "Hashable", none)]
      continue
    let ty := mkConst t (iv.levelParams.map mkLevelParam)
    -- per class: `none` absent, `some (inst, user)`
    let find (c : Name) : M (Option (Expr × Bool)) := do
      let inst? ← Meta.MetaM.run' do
        try some <$> (instantiateMVars (← Meta.synthInstance (← Meta.mkAppM c #[ty])))
        catch _ => pure none
      let some inst := inst? | return none
      let user := !isDerivedInstance env inst && (c != ``BEq ||
        (← Meta.MetaM.run' (try nonValueBEq? ty inst catch _ => pure (some inst))).isSome)
      return some (inst, user)
    let lower (inst : Expr) : M (Option Name) := do
      let some c := inst.constName? | return none
      let saved ← get
      lowerRoots #[c] exported
      if (← get).errors.size > saved.errors.size then
        set saved
        return none
      return some c
    let beq ← find ``BEq
    let beqUser := (beq.map (·.2)).getD false
    if let some (i, true) := beq then out := out ++ [(t, "BEq", ← lower i)]
    -- Rust's `Ord` must agree with `==`: Lean's `compare` is `Ord` only when
    -- a `LawfulBEqOrd` (or `LawfulEqOrd`, with an `==` that is `=`)
    -- instance says so; otherwise only `lean_compare` calls it
    let has (c : Name) (instArgs : Nat) : M Bool := Meta.MetaM.run' do
      try
        let _ ← Meta.synthInstance (← Meta.mkAppOptM c (#[some ty] ++ Array.replicate instArgs none))
        pure true
      catch _ => pure false
    let lawful : M Bool := do
      if beq.isSome && (← has ``Std.LawfulBEqOrd 2) then return true
      if !(← has ``Std.LawfulEqOrd 1) then return false
      return !beqUser || (← has ``LawfulBEq 1)
    match ← find ``Ord with
    | some (i, user) =>
      -- a derived `compare` with a structural `==` is the derived `Ord`
      if user || beqUser then
        let ok ← lawful
        if user || !ok then
          match ← lower i with
          | some f =>
            if ok then out := out ++ [(t, "Ord", some f)]
            else out := out ++ [(t, "Ord", none), (t, "Compare", some f)]
          | none => out := out ++ [(t, "Ord", none)]
    | none => if beqUser then out := out ++ [(t, "Ord", none)]
    if beqUser then
      match ← find ``Hashable with
      | some (i, true) => out := out ++ [(t, "Hashable", ← lower i)]
      | some (_, false) => pure ()
      | none => out := out ++ [(t, "Hashable", none)]
    if let some (i, true) ← find ``Inhabited then
      if let some f ← lower i then out := out ++ [(t, "Inhabited", some f)]
  return out

/-- Lower every `@[leanto]` declaration of `env` and everything it uses,
grouped by the Lean module that defines it (modules sorted by name). -/
def lowerAll (traits : Bool := false) : CoreM (Array IR.Module × Array LowerError) := do
  let env ← getEnv
  let tagged := Leanto.exportedDecls env
  let go : M (List (Name × String × Option Name)) := do
    lowerRoots tagged tagged.contains
    -- (Rust) the instances host traits follow, for the user types lowered
    -- so far and any their instances add
    let mut done : NameSet := {}
    let mut impls := []
    while true do
      let todo := (← get).typeOrder.toList.filter (!done.contains ·)
      if todo.isEmpty || !traits then break
      done := todo.foldl (·.insert ·) done
      impls := impls ++ (← traitImpls todo tagged.contains)
    -- tree and mutual recursion off the host stack (Leanto/Machine.lean),
    -- over everything lowered, the instances above included
    machinePass
    return impls
  let (impls, s) ← go.run {}
  let ((), s) ← lowerChecks.run s
  -- calls of a function that is just `a == b` on an enum-like inductive (a
  -- derived `BEq`): the comparison itself, where it is used
  let eqFns : NameSet := s.fns.foldl (init := {}) fun acc f =>
    match f.params, f.body with
    | [(p, _), (q, _)], [.return_ (.prim "enum_eq" [.var p', .var q'])] =>
      if p == p' && q == q' then acc.insert f.name else acc
    | _, _ => acc
  let s := if eqFns.isEmpty then s else
    { s with fns := s.fns.map fun f => { f with body := IR.mapExprs (inlineEnumEq eqFns) f.body } }
  -- only the functions the public ones reach: `@[leanto private]` ones that
  -- nothing uses, and helpers a rewrite made unused (`ctorIdx` behind a
  -- comparison that is now `===`), are dropped
  let pubRoots := tagged.filter (Leanto.isPublic env)
  let s := { s with fns := inlineSmallLib (libraryModule env · == `Lean) s.fns }
  let allFns := s.fns
  -- and the types those functions and the public types name, with the types
  -- of their fields
  let closeTypes (s : State) (start : List Name) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut todo := start
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      if let some t := s.types[n]? then
        seen := seen.insert n
        todo := t.decl.fieldTys.flatMap IR.Ty.names ++ todo
    return seen
  let keptOf (s : State) := closeTypes s (pubRoots.toList ++ s.fns.toList.flatMap IR.FnDecl.names)
  -- the instances the host traits of the types kept call (Rust) are kept too
  let kept0 := keptOf { s with fns := reachableFns pubRoots.contains s.fns }
  let impls := impls.filter (kept0.contains ·.1)
  let implFns : NameSet := impls.foldl (init := {}) fun acc (_, _, f) => match f with
    | some f => acc.insert f
    | none => acc
  let s := { s with fns := reachableFns (fun n => pubRoots.contains n || implFns.contains n) s.fns }
  let keptTypes := keptOf s
  -- what host code sees: the public declarations and the types their
  -- signatures name, with their field types
  let publicFns : NameSet := s.fns.foldl (init := {}) fun acc f =>
    if pubRoots.contains f.name then acc.insert f.name else acc
  let publicTypes := closeTypes s (pubRoots.toList ++
    (s.fns.filter (publicFns.contains ·.name)).toList.flatMap IR.FnDecl.sigNames)
  -- the functions deciding the invariants of the types that get a codec
  -- (public, not a class), for their decoders, with what they call and the
  -- types they name
  let checkFns : NameSet := publicTypes.foldl (init := {}) fun acc n =>
    if isClass env n then acc else
    ((s.types[n]?.map (·.invariants)).getD []).foldl (init := acc) fun acc i =>
      match i.check with | .ok (f, _) => acc.insert f | .error _ => acc
  let s := if checkFns.isEmpty then s else
    { s with fns := reachableFns (fun n => pubRoots.contains n || implFns.contains n || checkFns.contains n) allFns }
  let keptTypes := if checkFns.isEmpty then keptTypes else
    closeTypes s (pubRoots.toList ++ s.fns.toList.flatMap IR.FnDecl.names)
  -- source order within each module; Lean's library (`Init`, `Std`, …) is one
  -- module, `Lean`, in the order Lean imports it (dependencies first)
  let lib := libraryModule env
  let modIdx (n : Name) : Nat := (env.getModuleIdxFor? n).map (·.toNat) |>.getD 0
  let line (n : Name) : CoreM Nat := do
    -- `f.loop` and `f.rec` (Leanto/Machine.lean): after `f`
    let n := match n with
      | .str p s => if (s == "loop" || s == "rec") && (env.find? n).isNone then p else n
      | n => n
    return (← findDeclarationRanges? n).map (·.range.pos.line) |>.getD 0
  let key (n : Name) : CoreM (Nat × Nat) := do
    return (if lib n == `Lean then modIdx n else 0, ← line n)
  let before (a b : (Nat × Nat) × Name) : Bool :=
    a.1.1 < b.1.1 || (a.1.1 == b.1.1 && (a.1.2 < b.1.2 || (a.1.2 == b.1.2 && Name.lt a.2 b.2)))
  let types ← (s.typeOrder.filter keptTypes.contains).mapM fun n => return (← key n, n)
  -- ties (several declarations from one line, e.g. `deriving`) by name, so the
  -- order does not depend on what else is being generated
  let types := types.qsort before |>.filterMap fun (_, n) => s.types[n]?.map (·.decl)
  let fns ← s.fns.mapM fun f => return ((← key f.name, f.name), f)
  let fns := fns.qsort (fun a b => before a.1 b.1) |>.map (·.2)
  let s := { s with fns }
  let modOf (n : Name) : Name := lib n
  let mods := (types.map (modOf ·.name) ++ s.fns.map (modOf ·.name)).toList.eraseDups
  let mods := mods.toArray.qsort Name.lt
  let hidden (n : Name) : Bool := !publicFns.contains n && !publicTypes.contains n
  -- the hidden declarations each module uses from another one
  let mut users : Std.HashMap Name (List Name) := {}
  for (m, refs) in (types.map fun d => (modOf d.name, d.fieldTys.flatMap IR.Ty.names)) ++
      (s.fns.map fun f => (modOf f.name, f.names)) do
    for r in refs.eraseDups do
      if hidden r && modOf r != m && (keptTypes.contains r || publicFns.contains r || s.fns.any (·.name == r)) then
        let us := users.getD r []
        if !us.contains m then users := users.insert r (us ++ [m])
  -- a module that uses a hidden type sees its fields, and one that calls a
  -- hidden function its signature: those types are shared with it too
  let typeDecls : Std.HashMap Name IR.TypeDecl := types.foldl (fun acc d => acc.insert d.name d) {}
  let fnDecls : Std.HashMap Name IR.FnDecl := s.fns.foldl (fun acc f => acc.insert f.name f) {}
  let mut changed := true
  while changed do
    changed := false
    for (r, us) in users.toList do
      let inner := match typeDecls[r]?, fnDecls[r]? with
        | some d, _ => d.fieldTys.flatMap IR.Ty.names
        | none, some f => f.sigNames
        | none, none => []
      for t in inner.eraseDups do
        if hidden t && keptTypes.contains t then
          let cur := users.getD t []
          let add := us.filter fun u => u != modOf t && !cur.contains u
          if !add.isEmpty then
            users := users.insert t (cur ++ add)
            changed := true
  let modules := mods.map fun m =>
    let mtypes := (types.filter (modOf ·.name == m)).toList
    let mfns := (s.fns.filter (modOf ·.name == m)).toList
    let names := mtypes.map (·.name) ++ mfns.map (·.name)
    let hid := names.filter hidden
    { name := m, types := mtypes, fns := mfns, hidden := hid,
      shared := hid.filterMap fun n => (users[n]?).map (n, ·),
      classes := mtypes.filterMap fun d => if isClass env d.name then some d.name else none
      invariants := (mtypes.filter (!hidden ·.name)).flatMap fun d => (s.types[d.name]?.map (·.invariants)).getD []
      traitImpls := impls.filter (modOf ·.1 == m) : IR.Module }
  let errors ← s.errors.mapM fun e => do
    if e.loc.isSome then return e else return { e with loc := (← sourceLoc? e.decl) }
  -- the docstrings of types, constructors and fields (a copy at nullable
  -- arguments, `T._boxed.<shape>`, has its type's)
  let modules ← modules.mapM fun m => do
    let mut docs := []
    for d in m.types do
      let lean := match d.name with
        | .str (.str t "_boxed") _ => t
        | n => n
      let members : List String := match d with
        | .struct _ _ fs => fs.map fun f => if f.key.isEmpty then f.name else f.key
        | .union _ _ cs => cs.map (·.jsonTag)
        | .enum _ cs ts => cs.map (IR.enumTag cs ts)
      for (key, n) in (d.name, lean) :: members.map fun c => (d.name ++ .mkSimple c, lean ++ .mkSimple c) do
        if let some doc ← findDocString? env n then docs := docs ++ [(key, doc)]
    return { m with docs }
  return (modules, errors)

end Leanto.Lower
