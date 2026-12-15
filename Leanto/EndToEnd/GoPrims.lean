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
  .prod_mk, .prod_fst, .prod_snd, .list_length, .list_is_empty, .list_append,
  .string_append, .string_eq]

def goLinked (op : Prim) : Bool := goLinkedPrims.any fun q => decide (q = op)

end Leanto.EndToEnd
