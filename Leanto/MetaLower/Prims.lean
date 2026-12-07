import Leanto.MetaLower.Basic

/-!
# MetaLower: primitives, stdlib redirects and HashMap checks

Uses resolved `` ``Name `` for stable public stdlib APIs and unresolved
`` `Name `` for Lean internal/private helpers so one table works across
Lean releases without compile breakage.
-/

namespace Leanto.MetaLower

open Lean Meta

/-- Library functions that map directly to a Core IR runtime primitive. -/
def primTable : List (Name × String) := [
  -- Bounded numbers (`Leanto.Nat53`, `Leanto.Int53`)
  (``Leanto.Nat53.ofNat, "n53_of_nat"), (``Leanto.Nat53.mk, "n53_of_nat"),
  (``Leanto.Nat53.add, "n53_add"), (``Leanto.Nat53.sub, "n53_sub"), (``Leanto.Nat53.mul, "n53_mul"),
  (``Leanto.Nat53.div, "n53_div"), (``Leanto.Nat53.mod, "n53_mod"),
  (``Leanto.Nat53.min, "n53_min"), (``Leanto.Nat53.max, "n53_max"),
  (``Leanto.Nat53.decEq, "n53_eq"), (``Leanto.Nat53.decLt, "n53_lt"), (``Leanto.Nat53.decLe, "n53_le"),
  (``Leanto.Nat53.toInt53, "n53_to_i53"),
  (``Leanto.Int53.ofInt, "i53_of_int"), (``Leanto.Int53.ofNat, "i53_of_nat"), (``Leanto.Int53.mk, "i53_of_int"),
  (``Leanto.Int53.neg, "i53_neg"), (``Leanto.Int53.add, "i53_add"), (``Leanto.Int53.sub, "i53_sub"),
  (``Leanto.Int53.mul, "i53_mul"), (``Leanto.Int53.div, "i53_div"), (``Leanto.Int53.mod, "i53_mod"),
  (``Leanto.Int53.min, "i53_min"), (``Leanto.Int53.max, "i53_max"),
  (``Leanto.Int53.decEq, "i53_eq"), (``Leanto.Int53.decLt, "i53_lt"), (``Leanto.Int53.decLe, "i53_le"),
  (``Leanto.Int53.toNat53, "i53_to_n53"),
  -- Nat
  (``Nat.add, "nat_add"), (``Nat.sub, "nat_sub"), (``Nat.mul, "nat_mul"),
  (``Nat.div, "nat_div"), (``Nat.mod, "nat_mod"),
  (``Nat.decEq, "nat_eq"), (``Nat.beq, "nat_eq"),
  (``Nat.decLt, "nat_lt"), (``Nat.decLe, "nat_le"),
  (``Nat.blt, "nat_lt"), (``Nat.ble, "nat_le"),
  (``Nat.max, "nat_max"), (``Nat.min, "nat_min"),
  (``Nat.pow, "nat_pow"), (``Nat.land, "nat_land"), (``Nat.lor, "nat_lor"), (``Nat.xor, "nat_xor"),
  (``Nat.shiftLeft, "nat_shl"), (``Nat.shiftRight, "nat_shr"),
  (``Nat.repr, "nat_repr"), (`Nat.reprFast, "nat_repr"),
  -- Int
  (``Int.add, "int_add"), (``Int.sub, "int_sub"), (``Int.mul, "int_mul"),
  (``Int.ediv, "int_div"), (``Int.emod, "int_mod"), (``Int.neg, "int_neg"),
  (``Int.decEq, "int_eq"), (``Int.decLt, "int_lt"), (``Int.decLe, "int_le"),
  (``Int.ofNat, "int_of_nat"), (``Int.toNat, "int_to_nat"), (``Int.natAbs, "int_nat_abs"),
  (``Int.repr, "int_repr"),
  -- UInt64 (Wave 1 Agent 1 expands UInt8/16/32/64/USize completely)
  (``UInt64.add, "uint64_add"), (``UInt64.sub, "uint64_sub"), (``UInt64.mul, "uint64_mul"),
  (``UInt64.div, "uint64_div"), (``UInt64.mod, "uint64_mod"),
  (``UInt64.shiftRight, "uint64_shr"), (``UInt64.shiftLeft, "uint64_shl"),
  (``UInt64.toNat, "uint64_to_nat"), (``UInt64.ofNat, "uint64_of_nat"),
  -- Bool
  (``Bool.and, "bool_and"), (``Bool.or, "bool_or"), (``Bool.not, "bool_not"),
  (``and, "bool_and"), (``or, "bool_or"), (``not, "bool_not"),
  (``Bool.decEq, "bool_eq"), (``Bool.beq, "bool_eq"),
  -- String & Char
  (``String.append, "string_append"), (`String.Internal.append, "string_append"),
  (``String.length, "string_length"), (``String.decEq, "string_eq"),
  (``String.splitOn, "string_split_on"), (``String.intercalate, "string_intercalate"),
  (``Char.ofNat, "char_of_nat"), (``Char.toNat, "char_to_nat"),
  -- List / Array / Option
  (``List.foldl, "list_foldl"), (``List.map, "list_map"), (``List.length, "list_length"),
  (``List.reverse, "list_reverse"), (``List.append, "list_append"),
  (``List.filter, "list_filter"), (``List.filterMap, "list_filter_map"),
  (``List.any, "list_any"), (``List.all, "list_all"),
  (``List.find?, "list_find"), (``List.isEmpty, "list_is_empty"),
  (``List.head?, "list_head"), (``List.headD, "list_head_d"),
  (``List.take, "list_take"), (``List.drop, "list_dropn"),
  (``List.zip, "list_zip"), (``List.zipWith, "list_zip_with"),
  (``List.range, "list_range"), (``List.replicate, "list_replicate"),
  (``List.eraseIdx, "list_erase_idx"), (``List.partition, "list_partition"),
  (`List.get!Internal, "list_get_bang"), (`Array.get!Internal, "list_get_bang"),
  (``List.toArray, "array_to_list"),
  (``Array.push, "array_push"), (``Array.size, "array_size"),
  (``Array.toList, "array_to_list"), (``Array.extract, "array_extract"),
  (``Array.getD, "array_get_d"), (``Array.set!, "array_set"),
  (``Array.setIfInBounds, "array_set"), (``Array.set, "array_set"),
  (``Option.map, "option_map"), (``Option.getD, "option_get_d"),
  (``Option.isSome, "option_is_some"), (``Option.isNone, "option_is_none")
]

def lookupPrim? (n : Name) : Option String := primTable.lookup n

end Leanto.MetaLower
