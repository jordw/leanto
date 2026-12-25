import Leanto.Verification.Plain
import Leanto.Backend.Go.GoOps
import Leanto.Backend.Java.Java
import Leanto.Backend.Python.Python
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# Java: its operations

Each is Lean's own arithmetic (Leanto/Verification/Plain.lean). That what JavaPrint.lean writes for it gives the same, with the
functions of Rt.java that `Leanto/Backend/Java/Java.lean` has, is in JavaLaws.lean, which uses what is here.
-/
namespace Leanto.Backend.Java
open Leanto.Verification Leanto.Core Correctness.Runtime.Java

/-! ## The operations -/

/-- Rt.charOfNat: not a character is the character 0. -/
def charOfNat (n : Nat) : Nat := if n < 0xD800 ∨ (0xDFFF < n ∧ n ≤ 0x10FFFF) then n else 0
theorem charOfNat_eq (n : Nat) : charOfNat n = (Char.ofNat n).toNat := Correctness.Runtime.Python.rt_char_of_nat_eq n
abbrev javaop := Leanto.Verification.Plain.plainOp
abbrev javaLang := Leanto.Verification.Plain.plainLang
abbrev javaOK := @Leanto.Verification.Plain.plainOK
theorem toNat_eq (a : Int) : (if a < 0 then 0 else a) = ((a.toNat : Nat) : Int) := by split <;> omega
theorem low_bits (w n : Nat) : ((n : Int) % 2 ^ w).toNat = n % 2 ^ w := by
  rw [show (2 : Int) ^ w = ((2 ^ w : Nat) : Int) by simp, ← Int.natCast_emod, Int.toNat_natCast]

end Leanto.Backend.Java
