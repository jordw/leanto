import Leanto.IR.Prim

/-!
# Ruby primitives whose runtime function is linked to its proof (link 4)

The Ruby semantics (Correctness/Target/Ruby/Sem.lean) evaluates a primitive as
the IR does (`evalPrim`); the generated Ruby calls a runtime function, a core
method or a Ruby operator for it (`Leanto/Backend/Ruby.lean`, `bPrim`). A
primitive is *linked* when Correctness/EndToEnd/RubyPrims.lean proves, for it,
that what the generated Ruby calls (as the quoted runtime functions of
`runtime/rb/lib/leanto/runtime.rb` are transcribed there, or as a `-- model:`
clause states Ruby's core method) returns the value `evalPrim` returns, on every
argument the IR evaluator accepts (`RubyLink`, `rubyLink_of_linked`). A
function that evaluates any other primitive is not proved end to end.
-/

namespace Leanto.EndToEnd

open Leanto.IR

/-- The linked primitives (the table `Correctness.EndToEnd.rubyLink_of_linked`
proves, entry by entry). The map primitives are not in it: their links
(Correctness/EndToEnd/RubyMaps.lean) assume that the evaluator's maps are well
formed and their keys of one kind, and no theorem says so of a run yet. -/
def rubyLinkedPrims : List Prim := [
  .nat_add, .nat_sub, .nat_mul, .nat_div, .nat_mod, .nat_eq, .nat_lt, .nat_le,
  .int_add, .int_sub, .int_mul, .int_div, .int_mod, .int_eq, .int_lt, .int_le,
  .int_of_nat, .int_to_nat, .int_nat_abs, .int_neg, .nat_max, .nat_min,
  .bool_not, .bool_and, .bool_or, .string_append, .string_eq, .nat_repr, .int_repr,
  .prod_mk, .prod_fst, .prod_snd, .except_ok, .except_error,
  .option_none, .option_some, .option_is_some, .option_is_none, .option_get_d,
  .list_nil, .list_cons, .list_length, .list_is_empty, .list_reverse, .list_append,
  .list_foldl, .list_map, .string_length, .char_to_nat, .char_eq, .array_get_d,
  .list_all, .list_any, .list_filter, .list_filter_map, .list_head_d, .array_to_list,
  .array_extract, .char_le, .string_lt, .char_of_nat, .string_to_list, .string_of_list,
  .string_intercalate, .enum_eq,
  .option_map, .array_size, .array_get, .list_at, .list_done, .array_set, .array_push, .list_take,
  .list_dropn, .list_last, .list_erase_idx, .list_range, .panic_unless, .index_zero, .index_add,
  .array_foldl, .array_all, .char_val, .string_to_utf8, .n53_to_nat, .list_get_bang,
  .bool_eq, .nat_shr, .array_empty, .list_find, .array_modify, .array_erase_idx_bang,
  .list_merge_sort] ++
  -- the signed 64-bit operations, and the conversions between signed widths
  (["add", "sub", "mul", "div", "mod", "lt", "le", "neg", "of_nat", "to_sint8", "to_sint16",
    "to_sint32"].map fun op => Prim.sint 64 op) ++
  ([8, 16, 32].map fun w => Prim.sint w "to_sint64") ++
  ([8, 16, 32, 64].map fun w => Prim.sint w "eq") ++
  ([8, 16, 32, 64].flatMap fun w => ["add", "sub", "mul", "div", "mod", "and", "or", "xor", "shl",
    "shr", "not", "eq", "lt", "le", "to_nat", "of_nat"].map fun op => Prim.uint w op)

def rubyLinked (op : Prim) : Bool := rubyLinkedPrims.any fun q => decide (q = op)

end Leanto.EndToEnd
