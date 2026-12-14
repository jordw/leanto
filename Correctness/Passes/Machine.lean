import Correctness.Passes.MachineMono
import Correctness.Passes.MachineLoop
import Correctness.Passes.MachineGoal

/-!
# Machine: what is proved (proofs-0.8 M3)

See `docs/findings.md` (2026-12-12, "Machine is total"). The pieces, each against the total
evaluator and under `DepthMono` (`machine_depthMono` gives it from `ProbeZero`):

* `args_roundtrip`: the stack discipline of a call's arguments;
* `run_jump`, `run_back`, `run_ret_empty`: the three ways a state ends;
* `run_chain`, `loop_ret`, `loop_cont`: the `pc` dispatch and the loop;
* `push_run`, `pop_run`, `jump_run`: `Machine.push`, `Machine.pop`, `Machine.jump` emit those
  statements (under `hrefl`, that `Ty`'s `==` is reflexive).

**Not proved:** that the pass preserves the meaning of a function. The guards below pin the
axioms of the theorems that are.
-/

namespace Correctness.Passes

theorem machine_depthMono (hZ : Correctness.Eval.ProbeZero) : DepthMono := depthMono_of_probeZero hZ

#print axioms machine_depthMono
#print axioms args_roundtrip
#print axioms run_jump
#print axioms run_back
#print axioms run_ret_empty
#print axioms run_chain
#print axioms loop_ret
#print axioms loop_cont
#print axioms dispatchOf_eq
#print axioms jump_run
#print axioms push_run
#print axioms pop_run

end Correctness.Passes
