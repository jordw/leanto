import Leanto.IR.Prim

/-!
# Go primitives whose runtime function is linked to its proof (link 4)

The Go semantics (Correctness/Target/Go/Sem.lean) evaluates a primitive as the
IR does (`evalPrim`); the generated Go calls a runtime function, method or
operator for it. A primitive is *linked* when Correctness/EndToEnd/GoPrims.lean
proves, for every spelling the Go backend gives it, that the runtime function (as
Correctness/Runtime/Go*.lean transcribes it from `runtime/go/rt/rt.go`) or the
host operator returns the value `evalPrim` returns, on every argument the IR
evaluator accepts (`GoLink`, `goLink_of_linked`). A function that evaluates any
other primitive is not proved end to end.
-/

namespace Leanto.EndToEnd

open Leanto.IR

/-- The linked primitives (the table `Correctness.EndToEnd.goLink_of_linked`
proves, entry by entry). -/
def goLinkedPrims : List Prim := [
  .nat_add, .nat_sub, .nat_mul, .nat_div, .nat_mod, .nat_eq, .nat_lt, .nat_le,
  .int_add, .int_sub, .int_mul, .int_div, .int_mod, .int_eq, .int_lt, .int_le,
  .list_nil, .list_cons, .bool_not, .bool_and, .bool_or,
  .option_some, .option_none, .option_is_some, .option_is_none, .option_get_d,
  .prod_mk, .prod_fst, .prod_snd, .list_length, .array_size, .list_is_empty, .list_append,
  .string_append, .string_eq,
  .list_map, .list_foldl, .list_filter, .list_all, .list_any, .list_head, .list_last, .list_head_d,
  .list_reverse, .list_take, .list_dropn, .list_erase_idx, .list_range, .array_push, .array_get_d,
  .array_extract, .list_sum, .option_map, .except_ok, .except_error, .nat_repr, .int_repr,
  .string_length, .string_push, .char_eq, .char_lt, .char_le, .char_to_nat, .char_of_nat,
  .int_of_nat, .int_neg, .int_to_nat, .int_nat_abs, .nat_max, .nat_min, .nat_pow,
  .list_find, .list_partition, .list_foldr, .list_zip, .list_zip_with,
  .nat_shl, .nat_shr, .array_foldl, .array_filter, .array_all, .array_any, .list_filter_map, .array_set, .array_modify, .nat_land, .nat_lor, .nat_xor, .list_merge_sort,
  .string_intercalate, .string_to_utf8, .string_singleton,
  .string_to_list, .panic_unless, .list_get_bang, .char_val, .enum_eq, .panic,
  .string_of_list, .array_empty, .array_get] ++
  -- the float operations that are IEEE's own (not `pow`, `round`, `min`, `max`, the conversions)
  ([8, 16, 32, 64].flatMap fun a => ["to_sint8", "to_sint16", "to_sint32", "to_sint64"].map fun op => Prim.sint a op) ++
  ([FloatPrim.add, .sub, .mul, .div, .neg, .abs, .sqrt, .floor, .ceil, .eq, .lt, .le, .is_nan, .is_inf, .to_bits, .of_bits,
    .from_uint8, .from_uint16, .from_uint32, .from_uint64, .from_int8, .from_int16, .from_int32, .from_int64].map fun o => Prim.float o) ++
  -- the unsigned fixed-width operations, at each width the IR evaluates
  ([8, 16, 32, 64].flatMap fun w =>
    ["add", "sub", "mul", "div", "mod", "eq", "lt", "le", "to_nat", "of_nat", "and", "or", "xor", "shl", "shr",
      "not"].map fun op => Prim.uint w op) ++
  -- the signed `int64` operations (Go's native `int64`)
  (["add", "sub", "mul", "div", "mod", "eq", "lt", "le"].map fun op => Prim.sint 64 op) ++
  ([8, 16, 32, 64].flatMap fun w => ["neg", "not", "to_uint"].map fun op => Prim.sint w op) ++
  -- the narrower signed widths' arithmetic and comparisons
  ([8, 16, 32].flatMap fun w => ["add", "sub", "mul", "div", "mod", "eq", "lt", "le"].map fun op => Prim.sint w op) ++
  -- the conversions to and from `Nat` and `Int`, at each width
  ([8, 16, 32, 64].flatMap fun w => ["to_int", "to_nat", "of_nat", "of_int"].map fun op => Prim.sint w op)

def goLinked (op : Prim) : Bool := goLinkedPrims.any fun q => decide (q = op)

end Leanto.EndToEnd
