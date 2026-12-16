import Lean
import Leanto.IR
import Leanto.Bounded
import Leanto.Impl
import Leanto.Json

/-!
# Lowering: primitives, HashMap/HashSet tables, and String/Pos redirects

Part of `Leanto.Lower` (`Leanto/Lower.lean`).
Uses only public `Lean` / `Lean.Meta` APIs — zero compiler-internal imports.

Uses resolved `` ``Name `` for stable public stdlib APIs and unresolved
`` `Name `` for Lean internal/private helpers (`*.Internal.*`, `*TR`, etc.)
so one table stays resilient across Lean releases without compile breakage.
-/

namespace Leanto.Lower

open Lean Meta

/-! ## Runtime primitives -/

/-- Library functions that map directly to a Core IR runtime primitive.
Arguments are the function's value arguments, in order (type arguments and
proofs dropped). -/
def prims : List (Name × IR.Prim) := [
  -- Bounded numbers (`Leanto.Nat53`, `Leanto.Int53`)
  (``Leanto.Nat53.ofNat, .n53_of_nat), (``Leanto.Nat53.mk, .n53_of_nat),
  (``Leanto.Nat53.val, .n53_to_nat),
  (``Leanto.Nat53.add, .n53_add), (``Leanto.Nat53.sub, .n53_sub), (``Leanto.Nat53.mul, .n53_mul),
  (``Leanto.Nat53.div, .n53_div), (``Leanto.Nat53.mod, .n53_mod),
  (``Leanto.Nat53.min, .n53_min), (``Leanto.Nat53.max, .n53_max),
  (``Leanto.Nat53.decEq, .n53_eq), (``Leanto.Nat53.decLt, .n53_lt), (``Leanto.Nat53.decLe, .n53_le),
  (``Leanto.Nat53.instDecidableLt, .n53_lt), (``Leanto.Nat53.instDecidableLe, .n53_le),
  (``Leanto.Nat53.toInt53, .n53_to_i53),
  (``Leanto.Int53.ofInt, .i53_of_int), (``Leanto.Int53.ofNat, .i53_of_nat), (``Leanto.Int53.mk, .i53_of_int),
  (``Leanto.Int53.val, .i53_to_int),
  (``Leanto.Int53.neg, .i53_neg),
  (``Leanto.Int53.add, .i53_add), (``Leanto.Int53.sub, .i53_sub), (``Leanto.Int53.mul, .i53_mul),
  (``Leanto.Int53.div, .i53_div), (``Leanto.Int53.mod, .i53_mod),
  (``Leanto.Int53.min, .i53_min), (``Leanto.Int53.max, .i53_max),
  (``Leanto.Int53.decEq, .i53_eq), (``Leanto.Int53.decLt, .i53_lt), (``Leanto.Int53.decLe, .i53_le),
  (``Leanto.Int53.instDecidableLt, .i53_lt), (``Leanto.Int53.instDecidableLe, .i53_le),
  (``Leanto.Int53.toNat53, .i53_to_n53),
  -- Nat
  (``Nat.add, .nat_add), (``Nat.sub, .nat_sub), (``Nat.mul, .nat_mul),
  (``Nat.div, .nat_div), (``Nat.mod, .nat_mod),
  (``Nat.decEq, .nat_eq), (``Nat.beq, .nat_eq),
  (``Nat.decLt, .nat_lt), (``Nat.decLe, .nat_le),
  (``Nat.blt, .nat_lt), (``Nat.ble, .nat_le),
  (``instDecidableEqNat, .nat_eq),
  (``Nat.shiftRight, .nat_shr), (``Nat.shiftLeft, .nat_shl),
  (``Nat.max, .nat_max), (``Nat.min, .nat_min),
  (``Nat.pow, .nat_pow), (``Nat.land, .nat_land), (``Nat.lor, .nat_lor), (``Nat.xor, .nat_xor),
  (``Nat.repr, .nat_repr), (`Nat.reprFast, .nat_repr),
  -- Bool & Decidable
  (``Bool.and, .bool_and), (``Bool.or, .bool_or), (``Bool.not, .bool_not),
  (``and, .bool_and), (``or, .bool_or), (``not, .bool_not),
  (`Bool.Internal.and, .bool_and), (`Bool.Internal.or, .bool_or), (`Bool.Internal.not, .bool_not),
  (``instDecidableEqBool, .bool_eq), (``Bool.decEq, .bool_eq), (``Bool.beq, .bool_eq),
  (``instDecidableNot, .bool_not), (``instDecidableAnd, .bool_and), (``instDecidableOr, .bool_or),
  -- Char & String
  (``Char.ofNat, .char_of_nat), (`Char.ofNatAux, .char_of_nat), (``Char.toNat, .char_to_nat),
  (``Char.val, .char_val),
  (``Char.instDecidableLt, .char_lt), (``Char.instDecidableLe, .char_le),
  (``instDecidableEqChar, .char_eq),
  (``String.append, .string_append), (`String.Internal.append, .string_append),
  (``String.length, .string_length),
  (``String.decEq, .string_eq), (``String.Slice.beq, .string_eq), (``instDecidableEqString, .string_eq),
  (``String.decidableLT, .string_lt),
  (``String.intercalate, .string_intercalate),
  (`String.toListImpl, .string_to_list), (``String.toList, .string_to_list),
  (``String.mk, .string_of_list), (``String.ofList, .string_of_list),
  (``String.push, .string_push), (``String.singleton, .string_singleton),
  (``String.splitOn, .string_split_on),
  (``String.toUTF8, .string_to_utf8), (``String.toByteArray, .string_to_utf8),
  -- ByteArray (`Array UInt8`)
  (``ByteArray.foldl, .array_foldl), (``ByteArray.size, .array_size),
  -- List
  (``List.foldl, .list_foldl), (``List.foldr, .list_foldr),
  (``List.map, .list_map), (``List.mapIdx, .list_map_idx),
  (``List.length, .list_length), (``List.reverse, .list_reverse), (``List.append, .list_append),
  (``List.filter, .list_filter), (``List.filterMap, .list_filter_map),
  (``List.any, .list_any), (``List.all, .list_all),
  (``List.find?, .list_find), (``List.isEmpty, .list_is_empty),
  (``List.head?, .list_head), (``List.headD, .list_head_d), (``List.getLast?, .list_last),
  (``List.take, .list_take), (``List.drop, .list_dropn),
  (``List.zip, .list_zip), (``List.zipWith, .list_zip_with), (``List.zipIdx, .list_zip_idx),
  (``List.range, .list_range), (``List.replicate, .list_replicate),
  (``List.eraseIdx, .list_erase_idx), (``List.partition, .list_partition),
  (``List.getD, .array_get_d), (``List.mergeSort, .list_merge_sort),
  (``List.toArray, .array_to_list),
  -- List internal / tail-recursive helpers (unresolved names for version resilience)
  (`List.appendTR, .list_append), (`List.lengthTR, .list_length),
  (`List.mapTR, .list_map), (`List.filterTR, .list_filter),
  (`List.filterMapTR, .list_filter_map), (`List.takeTR, .list_take),
  (`List.replicateTR, .list_replicate), (`List.zipWithTR, .list_zip_with),
  (`List.eraseIdxTR, .list_erase_idx), (`List.foldrTR, .list_foldr),
  (`List.zipIdxTR, .list_zip_idx), (`List.toArrayAux, .array_to_list_aux),
  (`List.get!Internal, .list_get_bang),
  (`List.MergeSort.Internal.mergeSortTR, .list_merge_sort),
  -- Array
  (``Array.push, .array_push), (``Array.size, .array_size),
  (``Array.mkEmpty, .array_empty), (``Array.emptyWithCapacity, .array_empty),
  (``Array.empty, .array_empty),
  (``Array.toList, .array_to_list), (``Array.toListAppend, .list_append),
  (`Array.getInternal, .array_get), (`Array.get!Internal, .list_get_bang),
  (``Array.map, .list_map), (``Array.mapIdx, .list_map_idx),
  (``Array.append, .list_append), (``Array.isEmpty, .list_is_empty),
  (``Array.reverse, .list_reverse), (``Array.back?, .list_last),
  (``Array.all, .array_all), (``Array.any, .array_any), (``Array.foldl, .array_foldl),
  (``Array.filter, .array_filter), (``Array.extract, .array_extract),
  (``Array.find?, .list_find),
  (``Array.modify, .array_modify), (``Array.eraseIdx!, .array_erase_idx_bang),
  (``Array.eraseIdx, .list_erase_idx), (``Array.eraseIdxIfInBounds, .list_erase_idx),
  (``Array.replicate, .list_replicate), (``Array.range, .list_range),
  (``Array.getD, .array_get_d), (``Array.zipIdx, .list_zip_idx),
  (``Array.set!, .array_set), (``Array.setIfInBounds, .array_set), (``Array.set, .array_set),
  (``Vector.get, .array_get),
  -- Option, Except, Prod
  (``Option.map, .option_map), (``Option.getD, .option_get_d),
  (``Option.isSome, .option_is_some), (``Option.isNone, .option_is_none),
  (``Except.ok, .except_ok), (``Except.error, .except_error),
  (``Prod.mk, .prod_mk), (``Prod.fst, .prod_fst), (``Prod.snd, .prod_snd),
  (``MProd.mk, .prod_mk), (``MProd.fst, .prod_fst), (``MProd.snd, .prod_snd)
]

/-- `Float` primitives (IEEE-754 binary64; `docs/design.md §3.3`). Arithmetic,
`==`/`<`/`≤` and `sqrt`/`abs` are the host double's. The rest need Lean's
edge semantics (NaN, `±Inf`, `±0`, truncation, C `%f` printing), which the
runtimes provide. `Float.ofInt` lowers through the prims below
(`Float.ofNat`/`Float.ofInt`). -/
def floatPrims : List (Name × IR.Prim) := [
  (``Float.add, (IR.Prim.float .add)), (``Float.sub, (IR.Prim.float .sub)), (``Float.mul, (IR.Prim.float .mul)), (``Float.div, (IR.Prim.float .div)),
  (``Float.neg, (IR.Prim.float .neg)),
  (``Float.beq, (IR.Prim.float .eq)), (``Float.decLt, (IR.Prim.float .lt)), (``Float.decLe, (IR.Prim.float .le)),
  (``Float.isNaN, (IR.Prim.float .is_nan)), (``Float.isInf, (IR.Prim.float .is_inf)), (``Float.isFinite, (IR.Prim.float .is_finite)),
  (``Float.floor, (IR.Prim.float .floor)), (``Float.ceil, (IR.Prim.float .ceil)), (``Float.round, (IR.Prim.float .round)),
  (``Float.abs, (IR.Prim.float .abs)),
  (``Float.minimum, (IR.Prim.float .min)), (``Float.maximum, (IR.Prim.float .max)),
  (``Float.sqrt, (IR.Prim.float .sqrt)), (``Float.pow, (IR.Prim.float .pow)),
  (``Float.toString, (IR.Prim.float .to_string)),
  (``Float.ofNat, (IR.Prim.float .of_nat)), (``Nat.toFloat, (IR.Prim.float .of_nat)),
  (``Float.ofInt, (IR.Prim.float .of_int)), (``Int.toFloat, (IR.Prim.float .of_int)),
  (``Float.toUInt8, (IR.Prim.float .to_uint8)), (``Float.toUInt16, (IR.Prim.float .to_uint16)),
  (``Float.toUInt32, (IR.Prim.float .to_uint32)), (``Float.toUInt64, (IR.Prim.float .to_uint64)), (``Float.toUSize, (IR.Prim.float .to_uint64)),
  (``Float.toInt8, (IR.Prim.float .to_int8)), (``Float.toInt16, (IR.Prim.float .to_int16)),
  (``Float.toInt32, (IR.Prim.float .to_int32)), (``Float.toInt64, (IR.Prim.float .to_int64)), (``Float.toISize, (IR.Prim.float .to_int64)),
  (``Float.ofBits, (IR.Prim.float .of_bits)), (``Float.toBits, (IR.Prim.float .to_bits)),
  (``Float.ofScientific, (IR.Prim.float .of_scientific)),
  -- the fixed-width to-float conversions are exact (`Float.ofNat`-style rounding)
  (``UInt8.toFloat, (IR.Prim.float .from_uint8)), (``UInt16.toFloat, (IR.Prim.float .from_uint16)),
  (``UInt32.toFloat, (IR.Prim.float .from_uint32)), (``UInt64.toFloat, (IR.Prim.float .from_uint64)), (``USize.toFloat, (IR.Prim.float .from_uint64)),
  (``Int8.toFloat, (IR.Prim.float .from_int8)), (``Int16.toFloat, (IR.Prim.float .from_int16)),
  (``Int32.toFloat, (IR.Prim.float .from_int32)), (``Int64.toFloat, (IR.Prim.float .from_int64)), (``ISize.toFloat, (IR.Prim.float .from_int64))
]

/-- `Int` primitives (arbitrary precision; `/` and `%` are Euclidean). -/
def intPrims : List (Name × IR.Prim) := [
  (``Int.add, .int_add), (``Int.sub, .int_sub), (``Int.mul, .int_mul), (``Int.neg, .int_neg),
  (``Int.ediv, .int_div), (``Int.emod, .int_mod), (``Int.ofNat, .int_of_nat),
  (``Int.toNat, .int_to_nat), (``Int.natAbs, .int_nat_abs),
  (``Int.decEq, .int_eq), (`Int.instDecidableEq, .int_eq), (`instDecidableEqInt, .int_eq),
  (`Int.beq, .int_eq),
  (``Int.decLt, .int_lt), (``Int.decLe, .int_le),
  (``Int.repr, .int_repr)
]

/-- Fixed-width unsigned primitives, `uint<bits>_<op>`; results wrap.
`USize` is 64 bits wide (64-bit platforms only). -/
def uintPrims : List (Name × IR.Prim) := Id.run do
  let mut out := #[]
  for (ty, bits) in [(`UInt8, 8), (`UInt16, 16), (`UInt32, 32), (`UInt64, 64), (`USize, 64)] do
    for (op, p) in [("add", "add"), ("sub", "sub"), ("mul", "mul"), ("div", "div"), ("mod", "mod"),
        ("land", "and"), ("lor", "or"), ("xor", "xor"), ("shiftLeft", "shl"), ("shiftRight", "shr"),
        ("complement", "not"), ("decEq", "eq"), ("beq", "eq"), ("decLt", "lt"), ("blt", "lt"),
        ("decLe", "le"), ("ble", "le"), ("toNat", "to_nat"), ("ofNat", "of_nat"), ("ofNatLT", "of_nat")] do
      out := out.push (ty ++ Name.mkSimple op, IR.Prim.uint bits p)
    out := out.push (`Nat ++ Name.mkSimple s!"to{ty}", IR.Prim.uint bits "of_nat")
    out := out.push (Name.mkSimple s!"instDecidableEq{ty}", IR.Prim.uint bits "eq")
  return out.toList
/-- Fixed-width signed primitives, `sint<bits>_<op>`; results wrap modulo
`2^bits`, and `/`/`%` are the twos-complement machine ops (truncating,
/docs/design.md §3.4): `-7 / 2 = -3`, `-7 % 2 = -1` (sign of the dividend), so
they differ from `Int.ediv`/`emod` (Euclidean). `div` by 0 is 0, `mod` by 0 is
the dividend, and `min / -1` wraps to `min` (`-128 / -1 = -128`). Shifts move
by `(amount smod bits)` made non-negative; right shifts are arithmetic.
`ISize` is 64 bits wide (64-bit platforms only).

The cross-width conversion entries the loops below generate are mostly
**unreachable**: Lean v4.36.0 ships only the *same-width* signed↔unsigned
conversions (`Int8.toUInt8`, `UInt8.toInt8`, `UInt64.toInt64`; `#eval` a
field like `Int8.toUInt16` or `UInt8.toInt16` and the environment does not
contain it). The two loops that produce the dead entries are the
`("toUInt8".."toUSize"/"toUInt", "to_uint")` conversions and the
`UInt{8,16,32,64}`/`USize.toInt{bits}` entries. They are kept, because a
future toolchain that adds those fields must not lower them through this
table: a cross-width conversion sign-extends (the entries map to a
truncating `to_uint`), so leaving the table without them is the safe
failure. (The signed cross-width `Int8.toInt16`-style entries _are_
reachable, as are `UIntN`'s own unsigned widenings.) -/
def sintPrims : List (Name × IR.Prim) := Id.run do
  let mut out := #[]
  for (ty, bits) in [(`Int8, 8), (`Int16, 16), (`Int32, 32), (`Int64, 64), (`ISize, 64)] do
    for (op, p) in [("ofInt", "of_int"), ("ofNat", "of_nat"), ("toInt", "to_int"),
        ("toNatClampNeg", "to_nat"), ("toUInt8", "to_uint"), ("toUInt16", "to_uint"),
        ("toUInt32", "to_uint"), ("toUInt64", "to_uint"), ("toUSize", "to_uint"),
        ("toUInt", "to_uint"),
        ("ofUInt8", "of_uint"), ("ofUInt16", "of_uint"), ("ofUInt32", "of_uint"),
        ("ofUInt64", "of_uint"), ("ofUSize", "of_uint"), ("mk", "of_uint"),
        ("neg", "neg"), ("add", "add"), ("sub", "sub"), ("mul", "mul"),
        ("div", "div"), ("mod", "mod"), ("pow", "pow"), ("abs", "abs"),
        ("complement", "not"), ("land", "and"), ("lor", "or"), ("xor", "xor"),
        ("shiftLeft", "shl"), ("shiftRight", "shr"),
        ("decEq", "eq"), ("beq", "eq"), ("decLt", "lt"), ("decLe", "le")] do
      out := out.push (ty ++ Name.mkSimple op, IR.Prim.sint bits p)
    out := out.push (`Nat ++ Name.mkSimple s!"to{ty}", IR.Prim.sint bits "of_nat")
    out := out.push (`Int ++ Name.mkSimple s!"to{ty}", IR.Prim.sint bits "of_int")
    out := out.push (`Bool ++ Name.mkSimple s!"to{ty}", IR.Prim.sint bits "of_bool")
    out := out.push (Name.mkSimple s!"instDecidableEq{ty}", IR.Prim.sint bits "eq")
    out := out.push (`UInt8 ++ Name.mkSimple s!"to{ty}", IR.Prim.uint 8 s!"to_sint{bits}")
    out := out.push (`UInt16 ++ Name.mkSimple s!"to{ty}", IR.Prim.uint 16 s!"to_sint{bits}")
    out := out.push (`UInt32 ++ Name.mkSimple s!"to{ty}", IR.Prim.uint 32 s!"to_sint{bits}")
    out := out.push (`UInt64 ++ Name.mkSimple s!"to{ty}", IR.Prim.uint 64 s!"to_sint{bits}")
    out := out.push (`USize ++ Name.mkSimple s!"to{ty}", IR.Prim.uint 64 s!"to_sint{bits}")
  -- `Nat.toIntN`/`Int.toIntN` are `abbrev`s of `ofNat`/`ofInt`: covered by the
  -- entries `Nat.toInt8` / `Int.toInt8` etc. above.
  -- conversions between widths (`Int8.toInt16`, `Int32.toInt8`, …): truncate to
  -- the target width (`signExtend`, so widening a value in range is the identity)
  for (src, wf) in [(`Int8, 8), (`Int16, 16), (`Int32, 32), (`Int64, 64), (`ISize, 64)] do
    for (dst, wt) in [(`Int8, 8), (`Int16, 16), (`Int32, 32), (`Int64, 64), (`ISize, 64)] do
      if src != dst then
        out := out.push (src ++ Name.mkSimple s!"to{dst}", IR.Prim.sint wf s!"to_sint{wt}")
  return out.toList

/-- All plain runtime primitives combined (backward-compatible name). -/
def primTable : List (Name × IR.Prim) := prims ++ intPrims ++ uintPrims ++ floatPrims ++ sintPrims

/-- Constructors lowering builds directly (`List.nil`, `List.cons`, in
Lower/Expr.lean), with the primitive each one is.
Not in `primTable`, so lookups do not see them; the typed transcription
(Leanto/Transcribe.lean) reads both tables. -/
def constructorPrims : List (Name × IR.Prim) := [(``List.nil, .list_nil), (``List.cons, .list_cons)]

/-- Lean functions the typed transcription (Leanto/Transcribe.lean) reads for
primitives that lowering builds without a `primTable` entry (`Option.some` and
`none` are built by the `do` lowering, `List.sum` and `List.contains` are the
library functions a `Prim` stands for). Lowering does not read this table, so
generated code does not change. The printer skips an entry whose name is in
`primTable` (that entry is the one it reads), so the two tables cannot disagree
about a function. -/
def transcribeOnlyPrims : List (Name × IR.Prim) := [
  (``Option.some, .option_some), (``Option.none, .option_none),
  (``List.sum, .list_sum), (``List.contains, .list_contains),
  -- `seqKinds` only (Lower/Expr.lean)
  (``List.get?Internal, .list_get_opt)]

/-- Look up a plain runtime primitive for `n`. -/
def lookupPrim? (n : Name) : Option IR.Prim :=
  prims.lookup n <|> intPrims.lookup n <|> uintPrims.lookup n <|> floatPrims.lookup n <|> sintPrims.lookup n

/-- `Float` conversions that round to the nearest even (`Float.ofNat` and
`Nat.toFloat`, `Int.toFloat`, `UInt64.toFloat`…): the runtime primitives. -/
def floatFromPrims : List IR.Prim := [(IR.Prim.float .of_nat), (IR.Prim.float .of_int), (IR.Prim.float .from_uint64), (IR.Prim.float .from_int64), (IR.Prim.float .from_uint32), (IR.Prim.float .from_int32), (IR.Prim.float .from_uint8), (IR.Prim.float .from_int8), (IR.Prim.float .from_uint16), (IR.Prim.float .from_int16)]



/-- Casts along an equation (identities at run time), with the index of the
value argument they return. -/
def casts : List (Name × Nat) := [
  (``Eq.ndrec, 1), (``Eq.rec, 1), (``Eq.ndrec_symm, 1), (``Eq.mpr, 0), (``Eq.mp, 0),
  (``cast, 0), (``id, 0), (``Decidable.decide, 0)
]

/-- `UInt<a>.toUInt<b>`, `USize.toUInt<b>`, and `UInt<a>.toUSize` as `(fromBits, toBits)`
(`USize` is 64 bits wide). -/
def uintConv? (n : Name) : Option (Nat × Nat) :=
  let ws := [(`UInt8, 8), (`UInt16, 16), (`UInt32, 32), (`UInt64, 64), (`USize, 64)]
  ws.findSome? fun (a, wa) => ws.findSome? fun (b, wb) =>
    if a != b && n == a.str s!"to{b}" then some (wa, wb) else none

/-- `!` accessors out of range: `(name, op, isArray)`. -/
def bangOps : List (Name × IR.Prim × Bool) := [
  (`List.get!Internal, .list_get_bang, false),
  (`Array.get!Internal, .list_get_bang, true),
  (``Array.eraseIdx!, .array_erase_idx_bang, true),
  (``Array.set!, .array_set, true)
]

/-- Tail-recursive stdlib replacements (`@[csimp]` in Lean's compiler), checked
against `env.contains` so they stay resilient across Lean versions and avoid
quadratic `List.flatten` or deep non-tail recursion. -/
def trRedirects : List (Name × Name) := [
  (``List.takeWhile, `List.takeWhileTR),
  (``List.erase, `List.eraseTR),
  (``List.flatMap, `List.flatMapTR),
  (``List.flatten, `List.flattenTR)
]

def lookupTrRedirect? (env : Environment) (n : Name) : Option Name :=
  match trRedirects.lookup n with
  | some tr => if env.contains tr then some tr else none
  | none => none

/-- `USize` operations on a `for` loop's index or size (which lower as `Nat`). -/
def loopIndexOps : List (Name × IR.Prim) := [
  (``USize.add, .nat_add), (``USize.decLt, .nat_lt), (``USize.decLe, .nat_le),
  (``USize.decEq, .nat_eq), (``instDecidableEqUSize, .nat_eq)
]

/-! ## `Std.HashMap` and `Std.HashSet` -/

/-- Builtin key types of a native map/set. -/
def mapKeyTypes : List Name := [
  ``Nat, ``Int, ``String, ``Char, ``Bool, ``UInt8, ``UInt16, ``UInt32, ``UInt64,
  ``Int8, ``Int16, ``Int32, ``Int64, ``ISize,
  ``Leanto.Nat53, ``Leanto.Int53
]

/-- Can values of `k` be keys of a native map or set? Builtin key types, and
pairs, structures, and enums built from them: every target compares those by
value. The map's `BEq` must also be equality by value (`nonValueBEq?`). -/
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
      -- an abbreviation (`abbrev ReplicaId := Nat`)
      | some (.defnInfo dv) => k.getAppArgs.isEmpty && isValueKey env dv.value fuel
      | _ => false
where
  fieldTypes : Expr → List Expr
    | .forallE _ d b _ => if b.hasLooseBVars then [mkConst `«dependent»] else d :: fieldTypes b
    | _ => []

/-- `Std.HashMap` operations with a native primitive. -/
def mapPrims : List (Name × IR.Prim) := [
  (``Std.HashMap.insert, .map_insert), (``Std.HashMap.get?, .map_get),
  (``Std.HashMap.get, .map_get_present),
  (``Std.HashMap.getD, .map_get_d), (``Std.HashMap.contains, .map_contains),
  (``Std.HashMap.erase, .map_erase), (``Std.HashMap.size, .map_size),
  (``Std.HashMap.isEmpty, .map_is_empty), (``Std.HashMap.insertIfNew, .map_insert_if_new),
  (``Std.HashMap.alter, .map_alter), (``Std.HashMap.modify, .map_modify),
  (``Std.HashMap.union, .map_union), (``Std.HashMap.inter, .map_inter),
  (``Std.HashMap.diff, .map_diff), (``Std.HashMap.filter, .map_filter),
  (``Std.HashMap.all, .map_all), (``Std.HashMap.any, .map_any),
  (``Std.HashMap.ofList, .map_of_list), (``Std.HashMap.ofArray, .map_of_list),
  (``Std.HashMap.insertMany, .map_insert_many),
  -- Internal helpers that `GetElem?`, `Membership`, and do-blocks can unfold to
  (`Std.DHashMap.Internal.Raw₀.Const.get?, .map_get),
  (`Std.DHashMap.Internal.Raw₀.Const.get, .map_get_present),
  (`Std.DHashMap.Internal.Raw₀.Const.getD, .map_get_d),
  (`Std.DHashMap.Internal.Raw₀.contains, .map_contains),
  (`Std.DHashMap.Internal.Raw₀.insertIfNew, .map_insert_if_new),
  (`Std.DHashMap.Internal.Raw₀.insert, .map_insert),
  (`Std.DHashMap.Internal.Raw₀.erase, .map_erase),
  (`Std.DHashMap.contains, .map_contains),
  (`Std.DHashMap.Const.get?, .map_get),
  (`Std.DHashMap.Const.get, .map_get_present),
  (`Std.DHashMap.Const.getD, .map_get_d),
  (`Std.DHashMap.insert, .map_insert),
  (`Std.DHashMap.insertIfNew, .map_insert_if_new),
  (`Std.DHashMap.erase, .map_erase),
  (`Std.DHashMap.size, .map_size),
  (`Std.DHashMap.isEmpty, .map_is_empty)
]

/-- `Std.HashSet α` is a map from `α` to `Unit` (`Ty.map α .unit`):
`(set operation, map primitive, appends unit value)`. -/
def setPrims : List (Name × IR.Prim × Bool) := [
  (``Std.HashSet.insert, .map_insert, true), (``Std.HashSet.contains, .map_contains, false),
  (``Std.HashSet.erase, .map_erase, false), (``Std.HashSet.size, .map_size, false),
  (``Std.HashSet.isEmpty, .map_is_empty, false),
  (``Std.HashSet.emptyWithCapacity, .map_empty, false),
  (``Std.HashSet.union, .map_union, false), (``Std.HashSet.inter, .map_inter, false),
  (``Std.HashSet.diff, .map_diff, false), (``Std.HashSet.filter, .set_filter, false),
  (``Std.HashSet.all, .set_all, false), (``Std.HashSet.any, .set_any, false),
  (``Std.HashSet.beq, .set_eq, false), (``Std.HashSet.ofList, .set_of_list, false),
  (``Std.HashSet.ofArray, .set_of_list, false), (``Std.HashSet.insertMany, .set_insert_many, false)
]

/-! ## `Std.TreeMap` and `Std.TreeSet` (ordered; docs/design.md §3.3.1) -/

/-- Ordered map and set operations with a primitive: `(name, op, appendsUnit)`.
A set's `insert` appends the unit value; the comparator argument is dropped. -/
def orderedPrims : List (Name × IR.Prim × Bool) := [
  (``Std.TreeMap.empty, (IR.Prim.tmap .empty), false), (``Std.TreeMap.insert, (IR.Prim.tmap .insert), false),
  (``Std.TreeMap.erase, (IR.Prim.tmap .erase), false), (``Std.TreeMap.get?, (IR.Prim.tmap .get), false),
  (``Std.TreeMap.getD, (IR.Prim.tmap .get_d), false), (``Std.TreeMap.contains, (IR.Prim.tmap .contains), false),
  (``Std.TreeMap.size, (IR.Prim.tmap .size), false), (``Std.TreeMap.isEmpty, (IR.Prim.tmap .is_empty), false),
  (``Std.TreeMap.toList, (IR.Prim.tmap .to_list), false), (``Std.TreeMap.keys, (IR.Prim.tmap .keys), false),
  (``Std.TreeMap.values, (IR.Prim.tmap .values), false), (``Std.TreeMap.foldl, (IR.Prim.tmap .foldl), false),
  (``Std.TreeMap.filter, (IR.Prim.tmap .filter), false), (``Std.TreeMap.any, (IR.Prim.tmap .any), false),
  (``Std.TreeMap.all, (IR.Prim.tmap .all), false), (``Std.TreeMap.ofList, (IR.Prim.tmap .of_list), false),
  (``Std.TreeMap.ofArray, (IR.Prim.tmap .of_list), false),
  (``Std.TreeMap.minKey?, (IR.Prim.tmap .min_key), false), (``Std.TreeMap.maxKey?, (IR.Prim.tmap .max_key), false),
  (``Std.TreeSet.empty, (IR.Prim.tmap .empty), false), (``Std.TreeSet.insert, (IR.Prim.tmap .insert), true),
  (``Std.TreeSet.erase, (IR.Prim.tmap .erase), false), (``Std.TreeSet.contains, (IR.Prim.tmap .contains), false),
  (``Std.TreeSet.size, (IR.Prim.tmap .size), false), (``Std.TreeSet.isEmpty, (IR.Prim.tmap .is_empty), false),
  (``Std.TreeSet.toList, (IR.Prim.tmap .keys), false), (``Std.TreeSet.foldl, (IR.Prim.tmap .set_foldl), false),
  (``Std.TreeSet.filter, (IR.Prim.tmap .set_filter), false), (``Std.TreeSet.any, (IR.Prim.tmap .set_any), false),
  (``Std.TreeSet.all, (IR.Prim.tmap .set_all), false), (``Std.TreeSet.ofList, (IR.Prim.tmap .set_of_list), false),
  (``Std.TreeSet.ofArray, (IR.Prim.tmap .set_of_list), false),
  (``Std.TreeSet.min?, (IR.Prim.tmap .min_key), false), (``Std.TreeSet.max?, (IR.Prim.tmap .max_key), false)
]

/-- Look up a `Std.HashMap` native primitive. -/
def lookupMapPrim? (n : Name) : Option IR.Prim := mapPrims.lookup n

/-- Look up a `Std.HashSet` native primitive `(op, appendsUnit)`. -/
def lookupSetPrim? (n : Name) : Option (IR.Prim × Bool) :=
  (setPrims.find? (·.1 == n)).map fun (_, op, withUnit) => (op, withUnit)

/-- Bulk insertions whose collection argument may be an `Array` (`ofArray`,
`insertMany` at `ρ := Array _`): the primitives take a list. -/
def arrayArgOps : List IR.Prim := [.map_of_list, .map_insert_many, .set_of_list, .set_insert_many]

/-- The collection type of an `insertMany` call, when it is neither a `List`
nor an `Array` (inserting from another table depends on its order). -/
def badCollection? (n : Name) (args : Array Expr) : MetaM (Option Expr) := do
  let rho := if n == ``Std.HashSet.insertMany then args[3]?
    else if n == ``Std.HashMap.insertMany then args[4]? else none
  match rho with
  | some t =>
    let t ← whnfR t
    if t.isAppOf ``List || t.isAppOf ``Array then return none else return some t
  | none => return none

/-- Convert the collection argument to a list when the call passes an `Array`. -/
def listOfCollection (n : Name) (args : Array Expr) (vs : List IR.Expr) : MetaM (List IR.Expr) := do
  let rho := if n == ``Std.HashSet.insertMany then args[3]?
    else if n == ``Std.HashMap.insertMany then args[4]? else none
  let isArray ← do
    if n == ``Std.HashMap.ofArray || n == ``Std.HashSet.ofArray then pure true
    else match rho with
      | some t => pure ((← whnfR t).isAppOf ``Array)
      | none => pure false
  if isArray then
    match vs.reverse with
    | xs :: rest => return (IR.Expr.prim .array_to_list [xs] :: rest).reverse
    | [] => return vs
  else return vs

/-- `Std.HashSet` operations rejected because their result depends on the
order of the elements. -/
def setOrdered : List Name := [
  ``Std.HashSet.toList, ``Std.HashSet.toArray, ``Std.HashSet.fold,
  ``Std.HashSet.foldM, ``Std.HashSet.forM, ``Std.HashSet.forIn, ``Std.HashSet.partition
]

/-- `Std.HashMap` operations rejected because their result depends on the
order of the entries. -/
def mapOrdered : List Name := [
  ``Std.HashMap.toList, ``Std.HashMap.toArray, ``Std.HashMap.fold,
  ``Std.HashMap.foldM, ``Std.HashMap.keys, ``Std.HashMap.keysArray, ``Std.HashMap.values,
  ``Std.HashMap.valuesArray, ``Std.HashMap.forM, ``Std.HashMap.forIn, ``Std.HashMap.partition
]

/-- Whether `n` is an order-dependent `Std.HashMap` or `Std.HashSet` operation. -/
def isOrderedTableOp (n : Name) : Bool :=
  mapOrdered.contains n || setOrdered.contains n

/-- Iteration over a table in Lean's order, as primitives that list the
entries in the host's order (allowed only where order cannot be observed). -/
def iterOps : List (Name × IR.Prim) := [
  (``Std.HashSet.toList, .map_keys), (``Std.HashMap.keys, .map_keys),
  (``Std.HashMap.toList, .map_to_list), (``Std.HashMap.values, .map_values)
]

/-- List functions whose result, taken as a multiset, does not depend on the
order of the input list's elements, with the position of that list among
their arguments (type arguments included). -/
def orderBlindMaps : List (Name × Nat) := [
  (``List.map, 3), (`List.mapTR, 3), (``List.filter, 2),
  (`List.filterTR, 2), (``List.filterMap, 3), (`List.filterMapTR, 3)
]

/-- Consumers whose result does not depend on the order of the list at the
given argument position (type arguments included). -/
def orderBlindSinks : List (Name × Nat) := [
  (``Std.HashSet.ofList, 3), (``Std.HashSet.insertMany, 6),
  (``List.length, 1), (`List.lengthTR, 1), (``List.any, 1), (``List.all, 1),
  (``List.contains, 2), (``List.elem, 3), (``List.isEmpty, 1)
]

/-- Types that only exist inside Lean's hash table implementation. -/
def isHashMapInternal (ty : Expr) : Bool :=
  (ty.find? fun e => match e.constName? with
    | some n => (`Std.DHashMap).isPrefixOf n
    | none => false).isSome

/-- A `Std.HashMap`/`HashSet` operation or hash table internal. -/
def isHashOp (n : Name) : Bool :=
  (`Std.HashMap).isPrefixOf n || (`Std.HashSet).isPrefixOf n || (`Std.DHashMap).isPrefixOf n

/-- The key and value types of a hash table internal type (`DHashMap.Raw α
fun _ => β`, or a `Subtype` of one). -/
partial def internalMapArgs? (ty : Expr) : Option (Expr × Expr) := do
  let as := ty.getAppArgs
  let n ← ty.getAppFn.constName?
  if n == ``Subtype then return ← internalMapArgs? (← as[0]?)
  guard ((`Std.DHashMap).isPrefixOf n && as.size ≥ 2)
  match as[1]! with
  | .lam _ _ b _ => if b.hasLooseBVars then none else some (as[0]!, b)
  | _ => none

/-- Library functions with a typeclass argument that map to a primitive when
instantiated at one of the given builtin types. -/
def typedPrims : List (Name × List Name × IR.Prim) := [
  (``List.sum, [``Nat, ``Int], IR.Prim.list_sum),
  (``List.contains, [``Nat, ``Int, ``String, ``Char, ``Bool], IR.Prim.list_contains),
  (``Array.contains, [``Nat, ``Int, ``String, ``Char, ``Bool], IR.Prim.list_contains),
  (``List.elem, [``Nat, ``Int, ``String, ``Char, ``Bool], IR.Prim.list_elem)
] ++ mapPrims.map fun (n, op) => (n, [], op)

/-- The typed primitive for `n` applied to kernel `args`, if any. -/
def typedPrimOf? (env : Environment) (n : Name) (args : Array Expr) : MetaM (Option IR.Prim) := do
  let some (_, tys, op) := typedPrims.find? (·.1 == n) | return none
  let some t := args[0]? | return none
  let t ← whnfR t
  if tys.isEmpty then
    return if isValueKey env t then some op else none
  let some c := t.constName? | return none
  return if tys.contains c then some op else none

/-- Primitives with a `_boxed` variant, for when their type wraps a nullable
type argument in `Option`. `Option.map` has `option_map_boxed_in`/`_out`/`_both`. -/
def boxedPrims : List IR.Prim :=
  [.list_find, .list_head, .list_last, .option_get_d, .list_filter_map, .map_get, .map_alter]

/-- Primitives that only compare an `Option` with `none`, which is `null` boxed or not. -/
def boxAgnosticPrims : List IR.Prim := [.option_is_some, .option_is_none]

/-- The binders (0 = outermost) that `e` wraps in `Option` directly (`Option α`). -/
partial def optionBVars (e : Expr) (depth : Nat := 0) (acc : List Nat := []) : List Nat :=
  match e with
  | .app (.const ``Option _) (.bvar k) => if k < depth then (depth - 1 - k) :: acc else acc
  | .app f a => optionBVars a depth (optionBVars f depth acc)
  | .forallE _ d b _ | .lam _ d b _ => optionBVars b (depth + 1) (optionBVars d depth acc)
  | .mdata _ e => optionBVars e depth acc
  | _ => acc

/-- Effectful types, rejected in exported code. -/
def effectTypes : List Name := [
  ``IO, ``IO.RealWorld, ``EStateM, ``EIO, ``BaseIO, ``ST, ``EST, ``Task, ``IO.Ref, ``ST.Ref
]

/-- Runtime-internal types that only Lean's own fast paths use. -/
def internalTypes : List Name := [``FloatArray, ``Thunk]

/-- The iterator state of `String.split` (a `Map`/`FilterMap` over a
`SplitIterator`) or `String.splitInclusive`, exactly: an iterator built on
one of those (`(s.split p).map f`) is not one. -/
def isSplitIter (α : Expr) : Bool :=
  α.getAppFn.isConstOf ``String.Slice.SplitInclusiveIterator ||
    ((α.getAppFn.isConstOf `Std.Iterators.Types.FilterMap ||
      α.getAppFn.isConstOf `Std.Iterators.Types.Map) &&
      (α.getAppArgs[0]?.map (·.getAppFn.isConstOf ``String.Slice.SplitIterator)).getD false)

/-! ## `String.Slice`, `String.Pos`, and pattern redirects -/

/-- Error message for accessing a `String.Slice`'s underlying string or bounds. -/
def slicePositionsError : MessageData :=
  m!"a `String.Slice`'s underlying string and its bounds in that string (`str`, `startInclusive`, `endExclusive`, `Slice.Pos.str`) are not supported: leanto represents a slice by its contents. Positions within the slice (`startPos`, `endPos`, `find?`, `Pos.get`, …) work, and `copy` gives the contents"

/-- Error message for unsupported `Std.Iter` / `Std.IterM` iterators. -/
def iterError : MessageData :=
  m!"Lean's iterators (`Std.Iter`: `s.split p` in a `for` loop or a fold, `(s.split p).map f`, `s.positions`, `s.chars`, …) are not supported, except the pieces of a split as a list: take `(s.split p).toList` (or `toArray`) and loop over that, or `s.toList` for the characters"

/-- A string function taking a pattern (`String.dropWhile s pat`,
`String.Slice.contains s pat`, …): the operation's name in `Leanto.Impl`
and the positions of the string, the pattern, and (for `replace`) the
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
  | prim (op : IR.Prim)
  | impl (f : Name)
  /-- the `i`th value argument from the end (`0`: the last) -/
  | arg (i : Nat)
  /-- `p = endPos`: `nat_eq p (string_utf8_size s)` on `[s, p]` -/
  | atEnd
  /-- `nat_eq` on the last two value arguments (after the string) -/
  | eq
  /-- `Pos.Raw.next` on `[s, p]`: `p` plus the size of the character at `p` -/
  | next
  /-- `Pos.Raw.atEnd` on `[s, p]`: `p ≥ utf8ByteSize s` -/
  | atEndRaw
  | zero
  deriving Inhabited, BEq, Repr

/-- The functions on string positions, on a `String` or a `String.Slice`
(whose positions count from its start, so that the same definitions
apply to its contents). Proof arguments are erased; the string comes
first, then the positions. -/
def posFns : List (Name × PosFn) := [
  -- sizes and bounds
  (``String.utf8ByteSize, .prim .string_utf8_size), (``String.Slice.utf8ByteSize, .prim .string_utf8_size),
  (``String.rawEndPos, .prim .string_utf8_size), (``String.Slice.rawEndPos, .prim .string_utf8_size),
  (``String.endPos, .prim .string_utf8_size), (``String.Slice.endPos, .prim .string_utf8_size),
  (``String.startPos, .zero), (``String.Slice.startPos, .zero),
  -- the primitives
  (``String.Pos.Raw.get, .prim .string_get), (``String.get, .prim .string_get),
  (``String.Pos.Raw.get', .prim .string_get), (``String.get', .prim .string_get),
  (`String.decodeChar, .prim .string_get),
  (``String.Pos.get, .prim .string_get), (``String.Slice.Pos.get, .prim .string_get),
  (``String.Pos.Raw.isValid, .prim .string_is_valid), (``String.Pos.Raw.isValidForSlice, .prim .string_is_valid),
  (``String.Pos.Raw.prev, .prim .string_prev), (``String.prev, .prim .string_prev),
  (``String.Pos.Raw.extract, .prim .string_extract), (``String.extract, .prim .string_extract),
  -- raw positions
  (``String.Pos.Raw.get?, .impl ``Leanto.Impl.rawGet?), (``String.get?, .impl ``Leanto.Impl.rawGet?),
  (``String.Pos.Raw.get!, .impl ``Leanto.Impl.rawGetBang), (``String.get!, .impl ``Leanto.Impl.rawGetBang),
  (``String.Pos.Raw.next, .next), (``String.next, .next),
  (``String.Pos.Raw.next', .next), (``String.next', .next),
  (``String.Pos.Raw.atEnd, .atEndRaw), (``String.atEnd, .atEndRaw),
  -- valid positions, of a string or of a slice
  (``String.Pos.next, .next), (``String.Slice.Pos.next, .next), (`String.Slice.Pos.nextFast, .next),
  (``String.Pos.get?, .impl ``Leanto.Impl.posGet?), (``String.Slice.Pos.get?, .impl ``Leanto.Impl.posGet?),
  (``String.Pos.get!, .impl ``Leanto.Impl.posGetBang), (``String.Slice.Pos.get!, .impl ``Leanto.Impl.posGetBang),
  (``String.Pos.next?, .impl ``Leanto.Impl.posNext?), (``String.Slice.Pos.next?, .impl ``Leanto.Impl.posNext?),
  (``String.Pos.next!, .impl ``Leanto.Impl.posNextBang), (``String.Slice.Pos.next!, .impl ``Leanto.Impl.posNextBang),
  (``String.Pos.prev, .prim .string_prev), (``String.Slice.Pos.prev, .prim .string_prev),
  (``String.Pos.prev?, .impl ``Leanto.Impl.posPrev?), (``String.Slice.Pos.prev?, .impl ``Leanto.Impl.posPrev?),
  (``String.Pos.prev!, .impl ``Leanto.Impl.posPrevBang), (``String.Slice.Pos.prev!, .impl ``Leanto.Impl.posPrevBang),
  (``String.pos?, .impl ``Leanto.Impl.pos?), (``String.Slice.pos?, .impl ``Leanto.Impl.pos?),
  (``String.pos!, .impl ``Leanto.Impl.posBang), (``String.Slice.pos!, .impl ``Leanto.Impl.posBang),
  (``String.pos, .arg 0), (``String.Slice.pos, .arg 0),
  (``String.Pos.toSlice, .arg 0), (``String.Pos.ofToSlice, .arg 0),
  (``String.instDecidableEqPos, .eq), (``String.Slice.instDecidableEqPos, .eq),
  (`instDecidableEqRaw, .eq),
  (`String.instDecidableIsAtEnd, .atEnd), (`String.instDecidableIsAtEnd_1, .atEnd),
  -- slices between positions (a slice is its contents)
  (``String.sliceFrom, .impl ``Leanto.Impl.sliceFrom), (``String.Slice.sliceFrom, .impl ``Leanto.Impl.sliceFrom),
  (``String.sliceTo, .impl ``Leanto.Impl.sliceTo), (``String.Slice.sliceTo, .impl ``Leanto.Impl.sliceTo),
  (``String.slice, .prim .string_extract), (``String.Slice.slice, .prim .string_extract),
  (``String.Slice.mk, .prim .string_extract),
  (``String.slice?, .impl ``Leanto.Impl.slice?), (``String.Slice.slice?, .impl ``Leanto.Impl.slice?),
  (``String.slice!, .impl ``Leanto.Impl.sliceBang), (``String.Slice.slice!, .impl ``Leanto.Impl.sliceBang)
]

/-- Look up a string-position redirect for `n`. -/
def lookupPosFn? (n : Name) : Option PosFn := posFns.lookup n

/-- A search or split with a pattern that takes positions or gives them
(`String.find? s pat`, `String.Pos.find p pat`, `String.split s pat`):
`(operation, patternTypeArgIdx, valueArgIdxs)`. -/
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

/-- `Std.Iter.toList it` or `toArray` of the iterator of a `split` (`isSplitIter`). -/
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

end Leanto.Lower
