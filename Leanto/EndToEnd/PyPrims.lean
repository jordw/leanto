import Leanto.IR.Prim

/-!
# Python primitives whose spelling is linked to its proof (link 4)

The Python semantics (Correctness/Target/Py/Sem.lean) evaluates a primitive as
the IR does (`evalPrim`); the generated Python spells it as a host operator or
a call of the runtime (`Leanto/Backend/Python.lean`, `prim`, `primSp`,
`binOps`). A primitive is *linked* when Correctness/EndToEnd/PyPrims.lean
proves that every spelling the printer gives it (the host operator, under its
`-- model:` clause, or the runtime function, as Correctness/Runtime/Python.lean
transcribes it from `runtime/py/leanto_rt/__init__.py`) returns the value
`evalPrim` returns, on every argument the IR evaluator accepts (`PyLink`,
`pyLink_of_linked`). A function that evaluates any other primitive is not
proved end to end.
-/

namespace Leanto.EndToEnd

open Leanto.IR

/-- The linked primitives (the table `Correctness.EndToEnd.Py.pyLink_of_linked`
proves, entry by entry). -/
def pyLinkedPrims : List Prim := [
  .nat_add, .nat_sub, .nat_mul, .nat_div, .nat_mod, .nat_eq, .nat_lt, .nat_le, .nat_max, .nat_min,
  .nat_pow,
  .int_add, .int_sub, .int_mul, .int_div, .int_mod, .int_eq, .int_lt, .int_le,
  .int_neg, .int_of_nat, .int_to_nat, .int_nat_abs,
  .bool_not, .bool_and, .bool_or,
  .string_append, .string_eq, .char_eq,
  .prod_mk, .prod_fst, .prod_snd,
  .list_nil, .list_cons, .list_length, .list_is_empty,
  .option_none, .option_some, .option_is_some, .option_is_none, .option_get_d,
  .list_foldl, .list_map,
  .bool_eq, .char_lt, .char_le, .char_to_nat,
  .option_map, .list_range, .string_to_list, .string_of_list, .map_empty]

def pyLinked (op : Prim) : Bool := pyLinkedPrims.any fun q => decide (q = op)

end Leanto.EndToEnd
