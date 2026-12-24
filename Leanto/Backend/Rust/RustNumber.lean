import Leanto.Backend.Rust.RustStd
import Leanto.Backend.Rust.RustState
/-!
# The Rust runtime writes a number's digits as Lean does

Taken for granted: `Display` of `u64`, `i64`, `BigUint` and `BigInt` writes `Nat.repr`'s and `Int.repr`'s digits.
-/
namespace Correctness.Runtime.RustNumber
open HostRust Correctness.Runtime.Rust Leanto.Backend.Rust.Model Leanto.Verification

/-! ## `to_string` -/

/- source: Leanto/Backend/Rust/num.rs
impl fmt::Display for Nat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            N::Small(n) => fmt::Display::fmt(n, f),
            N::Big(b) => fmt::Display::fmt(b, f),
        }
    }
}
-/
def natToString : N → String | .small n => Nat.repr n | .big b => Nat.repr b
theorem natToString_ok (n : N) : natToString n = Nat.repr n.val := by cases n <;> rfl

end Correctness.Runtime.RustNumber
