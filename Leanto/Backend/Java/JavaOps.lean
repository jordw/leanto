import Leanto.Verification.Plain
import Leanto.Backend.Go.GoOps
import Leanto.Backend.Java.Java
import Leanto.Backend.Python.Python
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# Java: how it holds numbers, and its operations

`javaop` is trusted to be what `Leanto/Backend/Java/JavaPrint.lean` writes for each operation. A Nat or an Int is a
`BigInteger`, whose `add`, `subtract` and `multiply` are exact; the functions of Rt.java that divide are
transcribed in `Leanto/Backend/Java/Java.lean`. A character is an `int`. A number of fixed width is a
`long` of the same low bits: below 64 bits that is the number itself. Strings compare by their
characters. `javaOK`: each operation gives what the core's gives.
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
