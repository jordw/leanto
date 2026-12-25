import Leanto.Verification.Plain
import Leanto.Backend.Go.GoOps
import Leanto.Backend.Python.Python
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# Python: how it holds numbers, and its operations

`pyop` is trusted to be what `Leanto/Backend/Python/PyPrint.lean` writes for each operation. Every number is an `int`,
which has no limit; `Leanto/Backend/Python/Python.lean` has the functions of rt.py that divide. Strings
compare by their characters. `pyOK`: each operation gives what the core's gives.
-/
namespace Leanto.Backend.Python
open Leanto.Verification Leanto.Core Correctness.Runtime.Python

/-! ## The operations -/
abbrev pyop := Leanto.Verification.Plain.plainOp
abbrev pyLang := Leanto.Verification.Plain.plainLang
abbrev pyOK := @Leanto.Verification.Plain.plainOK
theorem toNat_eq (a : Int) : (if a < 0 then 0 else a) = ((a.toNat : Nat) : Int) := by split <;> omega
theorem low_bits (w n : Nat) : (HostPyBitAnd (n : Int) (2 ^ w - 1)).toNat = n % 2 ^ w := by
  unfold HostPyBitAnd
  rw [Int.sub_add_cancel, show (2 : Int) ^ w = ((2 ^ w : Nat) : Int) by simp, ← Int.natCast_emod, Int.toNat_natCast]

end Leanto.Backend.Python
