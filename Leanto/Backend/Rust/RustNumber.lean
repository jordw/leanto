import Leanto.Backend.Rust.RustStd
import Leanto.Backend.Rust.RustState
/-!
# The Rust runtime writes a number's digits as Lean does

Taken for granted: `Display` of `u64`, `i64`, `BigUint` and `BigInt` writes `Nat.repr`'s and `Int.repr`'s digits.
-/
namespace Correctness.Runtime.RustNumber
open HostRust Correctness.Runtime.Rust Leanto.Backend.Rust.Model Leanto.Verification

/-! ## `to_string` -/

/-! `Display for Nat` of num.rs -/
def natToString : N → String | .small n => Nat.repr n | .big b => Nat.repr b
theorem natToString_ok (n : N) : natToString n = Nat.repr n.val := by cases n <;> rfl

end Correctness.Runtime.RustNumber
