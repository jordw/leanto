import Correctness.Validate.FloatIr
import Correctness.Validate.NumbersIr
import Fixtures.Float
import Fixtures.Numbers

/-!
# Translation validation for one-primitive functions (proposals/proofs-0.8.md, M0)

The spike's rows 6 and 9 (`docs/spikes/proofs-0.8/Stage1Translation.lean`):
functions whose plain IR is one primitive applied to the parameters, printed
by `leanto dump-ir --lean` (FloatIr.lean, NumbersIr.lean). Each theorem says
the source function equals its typed transcription. Nothing is assumed: the
`Float` values are Lean's own, opaque on both sides, so the equations hold by
unfolding the instances (`a + b` is `Float.add a b`, `a / b` is `UInt32.div a b`).
-/

namespace Correctness.Validate.OneOp

theorem float_add_eq : Fixtures.Float.add = Fixtures.Float.add_ir := rfl

theorem float_pow2_eq : Fixtures.Float.pow2 = Fixtures.Float.pow2_ir := rfl

theorem numbers_udiv_eq : Fixtures.Numbers.udiv = Fixtures.Numbers.udiv_ir := rfl

/-- info: 'Correctness.Validate.OneOp.float_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Validate.OneOp.float_add_eq

/-- info: 'Correctness.Validate.OneOp.float_pow2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Validate.OneOp.float_pow2_eq

/-- info: 'Correctness.Validate.OneOp.numbers_udiv_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Correctness.Validate.OneOp.numbers_udiv_eq

end Correctness.Validate.OneOp
