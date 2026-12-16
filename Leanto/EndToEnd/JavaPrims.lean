import Leanto.IR.Prim

/-!
# Java primitives whose runtime function is linked to its proof (link 4)

The Java semantics (Correctness/Target/Java/Sem.lean) evaluates a primitive as
the IR does (`evalPrim`); the generated Java calls a runtime method, a JDK
method or a host operator for it (`Leanto/Backend/Java.lean`, `bPrim`). A
primitive is *linked* when Correctness/EndToEnd/JavaPrims.lean proves, for it,
that what the generated Java calls (as Correctness/Runtime/Java.lean transcribes
`runtime/java/leanto/rt/Rt.java`, or as a `-- model:` clause states the JDK's
method) returns the value `evalPrim` returns, on every argument the IR
evaluator accepts (`JavaLink`, `javaLink_of_linked`). A function that evaluates
any other primitive is not proved end to end.
-/

namespace Leanto.EndToEnd

open Leanto.IR

/-- The linked primitives (the table `Correctness.EndToEnd.javaLink_of_linked`
proves, entry by entry). -/
def javaLinkedPrims : List Prim := [
  .nat_add, .nat_sub, .nat_mul, .nat_div, .nat_mod, .nat_eq, .nat_lt, .nat_le,
  .int_add, .int_sub, .int_mul, .int_div, .int_mod, .int_eq, .int_lt, .int_le,
  .int_of_nat, .int_to_nat, .int_nat_abs,
  .list_nil, .list_cons, .bool_not, .bool_and, .bool_or, .string_append,
  .prod_mk, .prod_fst, .prod_snd, .except_ok, .except_error,
  .list_append, .list_foldl, .list_map, .list_reverse, .list_is_empty,
  .option_none, .option_some, .option_is_some, .option_is_none, .string_eq,
  .nat_max, .nat_min, .int_neg, .option_get_d,
  .nat_repr, .int_repr, .char_to_nat, .char_eq, .char_lt, .char_le, .string_length,
  .list_length, .array_get_d, .list_any, .list_all, .list_filter, .list_sum,
  .char_of_nat, .string_push, .list_head_d, .array_push, .option_map, .nat_shl, .nat_shr,
  .nat_pow, .array_foldl, .array_extract,
  .array_size, .list_head, .list_last, .list_take, .list_dropn, .list_erase_idx, .array_set,
  .list_range, .list_zip, .nat_land, .nat_lor, .nat_xor,
  .list_find, .list_zip_with, .list_foldr, .list_partition, .list_filter_map, .array_modify,
  .array_any, .array_all, .array_filter, .list_merge_sort, .string_singleton, .string_intercalate,
  .enum_eq, .bool_eq, .array_get, .list_get_bang, .panic_unless, .string_to_list, .string_of_list,
  .string_to_utf8, .char_val, .array_empty, .array_erase_idx_bang, .index_zero, .index_add,
  .index_lt, .list_done, .list_at, .n53_to_nat, .string_lt,
  .n53_add, .n53_sub, .n53_min, .n53_max, .n53_eq, .n53_lt, .n53_le, .i53_add, .i53_sub, .i53_min,
  .i53_max, .i53_eq, .i53_lt, .i53_le, .n53_lit, .i53_lit, .n53_of_nat, .i53_of_int, .i53_of_nat,
  .n53_to_i53, .i53_to_n53, .i53_to_int, .i53_neg, .panic, .list_replicate, .array_to_list,
  .list_zip_idx, .map_empty] ++
  -- the unsigned fixed-width operations, at each width the IR evaluates
  ([8, 16, 32, 64].flatMap fun w =>
    ["add", "sub", "mul", "div", "mod", "eq", "lt", "le", "to_nat", "of_nat", "and", "or", "xor", "shl", "shr",
      "not"].map fun op => Prim.uint w op) ++
  -- the signed operations and conversions, at each width
  ([8, 16, 32, 64].flatMap fun w =>
    ["add", "sub", "mul", "div", "mod", "eq", "lt", "le", "to_int", "to_nat", "of_nat", "of_int",
      "to_sint8", "to_sint16", "to_sint32", "to_sint64", "neg"].map fun op => Prim.sint w op) ++
  -- the `double` operations
  ([.add, .sub, .mul, .div, .neg, .floor, .ceil, .abs, .sqrt, .eq, .lt, .le, .is_nan, .is_inf,
    .is_finite, .to_bits, .of_bits, .from_uint8, .from_uint16, .from_uint32, .from_uint64,
    .from_int8, .from_int16, .from_int32, .from_int64, .to_int8, .to_int16, .to_int32,
    .to_int64, .of_scientific].map Prim.float)

def javaLinked (op : Prim) : Bool := javaLinkedPrims.any fun q => decide (q = op)

end Leanto.EndToEnd
