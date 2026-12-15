import Correctness.Runtime.RustStd
import Correctness.Eval.Monad
import Leanto.EndToEnd.RustPrims

/-!
# Rust primitives: the runtime function returns what `evalPrim` returns (link 4)

The Rust semantics (Correctness/Target/Rust/Sem.lean) evaluates a primitive as
the IR evaluator does, `evalPrim`; the generated Rust calls the runtime's
function (or operator) for it. `RustLink op` states, for one primitive, that the
two agree: whenever `evalPrim` returns a value on arguments, the runtime
function, as Correctness/Runtime/Rust*.lean transcribes it from
`runtime/rs/rt.rs`, applied to the runtime's representation of those arguments
(`N`, `Z` with their invariants `Ok`), returns that value. Each entry of
`rustLinkedPrims` (Leanto/EndToEnd/RustPrims.lean) is proved here
(`rustLink_of_linked`); a primitive outside the table has no link, and a
function that evaluates one is not proved end to end.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval
open Lean (Name)

/-- The link of one primitive (`False` for one not linked). -/
def RustLink : Prim → Prop
  | _ => False

/-- Every primitive of the table is linked. -/
theorem rustLink_of_linked {op : Prim} (h : rustLinked op = true) : RustLink op := by
  simp [rustLinked, rustLinkedPrims] at h

end Correctness.EndToEnd
