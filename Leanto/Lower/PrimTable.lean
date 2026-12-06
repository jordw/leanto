import Lean
import Leanto.IR
import Leanto.Bounded
import Leanto.Impl
import Leanto.Json

/-!
# Lowering: the primitive tables

The library functions that lower to a runtime primitive, applied to their
value arguments (`prims`, the `Int` and `UInt*` tables, casts). Only
`lowerConst` (Lower/Const.lean) and the driver use them, so adding a
primitive rebuilds only those. Part of `Leanto.Lower` (Leanto/Lower.lean).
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
  -- `find?` is written over `Id` (`forIn`); the list's search is the same
  (``Array.find?, "list_find"),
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

end Leanto.Lower
