import Leanto.IR.Prim

/-!
# Rust primitives whose runtime function is linked to its proof (link 4)

The Rust semantics (Correctness/Target/Rust/Sem.lean) evaluates a primitive as
the IR does (`evalPrim`); the generated Rust calls a runtime function or a host
operator for it. A primitive is *linked* when Correctness/EndToEnd/RustPrims.lean
proves, for it, that the runtime function (as Correctness/Runtime/Rust*.lean
transcribes it from `runtime/rs/rt.rs`) returns the value `evalPrim` returns,
on every argument the IR evaluator accepts (`RustLink`, `rustLink_of_linked`).
A function that evaluates any other primitive is not proved end to end.
-/

namespace Leanto.EndToEnd

open Leanto.IR

/-- The linked primitives (the table `Correctness.EndToEnd.rustLink_of_linked`
proves, entry by entry). -/
def rustLinkedPrims : List Prim := [
  .nat_add, .nat_sub, .nat_mul, .nat_div, .nat_mod, .nat_eq, .nat_lt, .nat_le,
  .int_add, .int_sub, .int_mul, .int_div, .int_mod, .int_eq, .int_lt, .int_le,
  .list_nil, .list_cons, .bool_not, .bool_and, .bool_or,
  .prod_mk, .prod_fst, .prod_snd, .string_append, .list_map, .list_foldl,
  .int_of_nat, .int_neg, .nat_max, .char_to_nat, .string_length, .list_length, .option_get_d,
  .list_append, .list_head_d, .list_filter,
  .nat_repr, .int_repr, .nat_min, .int_to_nat, .nat_pow, .string_eq, .string_push, .char_eq,
  .char_lt, .char_le, .list_all, .list_any, .option_none, .option_some, .list_reverse, .list_range,
  .char_of_nat, .int_nat_abs, .option_is_none, .list_last, .array_push, .array_get_d, .list_sum,
  .except_ok, .except_error, .list_head, .list_take, .list_dropn, .list_erase_idx,
  .nat_shl, .nat_shr, .array_extract, .option_map,
  .string_to_list, .panic_unless, .list_get_bang, .array_size, .list_is_empty, .char_val, .string_of_list, .array_empty, .array_get,
  .enum_eq, .panic, .option_is_some, .list_find, .list_partition, .list_foldr, .list_zip, .list_zip_with,
  .list_filter_map, .array_set, .array_modify, .string_intercalate] ++
  -- the float operations that are IEEE's own, through the runtime's canonical-NaN wrappers (not
  -- `pow`, `round`, `min`, `max`, `of_nat`, `of_int`, `to_string`, the `to_int*` / `to_uint*` conversions)
  ([FloatPrim.add, .sub, .mul, .div, .neg, .abs, .sqrt, .floor, .ceil, .eq, .lt, .le, .is_nan, .is_inf,
    .to_bits, .of_bits, .from_uint8, .from_uint16, .from_uint32, .from_uint64, .from_int8, .from_int16,
    .from_int32, .from_int64].map fun o => Prim.float o) ++
  -- the signed fixed-width operations, at each width the IR evaluates
  ([8, 16, 32, 64].flatMap fun w =>
    ["add", "sub", "mul", "div", "mod", "eq", "lt", "le", "neg", "of_nat", "to_sint8", "to_sint16", "to_sint32",
      "to_sint64"].map fun op => Prim.sint w op) ++
  -- the unsigned fixed-width operations, at each width the IR evaluates
  ([8, 16, 32, 64].flatMap fun w =>
    ["add", "sub", "mul", "div", "mod", "eq", "lt", "le", "to_nat", "of_nat"].map fun op => Prim.uint w op)

def rustLinked (op : Prim) : Bool := rustLinkedPrims.any fun q => decide (q = op)

end Leanto.EndToEnd
