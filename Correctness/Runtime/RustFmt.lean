import Correctness.Runtime.Rust

/-!
# Rust runtime: `Display` of `Nat` and `Int` (link 4 of the end-to-end chain)

`n.to_string()` on a `Nat` or `Int` (the generated Rust for `Nat.repr` and `Int.repr`) is
`ToString::to_string`, the blanket impl for `Display` types, which writes what `Display::fmt`
writes. The runtime's `Display` for `Nat` and `Int` dispatch on the representation, to the
host's `u64`/`i64` impl for `Small` and to num-bigint's `BigUint`/`BigInt` impl for `Big`.
Both host impls write the decimal digits (with a `-` for a negative number); Lean's
`Nat.repr` and `Int.repr` are those digits.
-/

namespace Correctness.Runtime.RustFmt
open Correctness.Runtime.Rust

-- model: `impl Display for u64` (core::fmt::num): the decimal digits, no sign, no padding.
def hDisplayU64 (x : Nat) : String := Nat.repr x
-- model: `impl Display for i64` (core::fmt::num): the decimal digits, `-` first for a negative.
def hDisplayI64 (x : Int) : String := Int.repr x
-- model: num-bigint `impl Display for BigUint` / `BigInt` (`to_str_radix(10)` through `fmt::Display`):
-- the decimal digits, `-` first for a negative (H-big).
def hDisplayBigU (x : Nat) : String := Nat.repr x
def hDisplayBigI (x : Int) : String := Int.repr x

/- source: runtime/rs/rt.rs
impl fmt::Display for Nat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            N::Small(n) => fmt::Display::fmt(n, f),
            N::Big(b) => fmt::Display::fmt(b, f),
        }
    }
}
-/
def natDisplay (n : N) : String :=
  match n with
  | .small x => hDisplayU64 x
  | .big b => hDisplayBigU b

/- source: runtime/rs/rt.rs
impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            I::Small(n) => fmt::Display::fmt(n, f),
            I::Big(b) => fmt::Display::fmt(b, f),
        }
    }
}
-/
def intDisplay (n : Z) : String :=
  match n with
  | .small x => hDisplayI64 x
  | .big b => hDisplayBigI b

theorem natDisplay_spec (n : N) : natDisplay n = Nat.repr n.val := by
  cases n <;> rfl

theorem intDisplay_spec (n : Z) : intDisplay n = Int.repr n.val := by
  cases n <;> rfl

end Correctness.Runtime.RustFmt
