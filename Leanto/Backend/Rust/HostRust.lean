/-!
# Host model for the Rust runtime: Rust's integers, `char`/`str`, and num-bigint (trusted)

Every definition here is an *H-clause*: an assumption about the host, not a
proof. Each is marked `-- model:` and cites the text it stands for.
`Leanto/Backend/Rust/Rust.lean` and `RustStd.lean` prove the runtime's functions
equal to Lean's primitives over these definitions and nothing else.

The H-clauses, for the audit:
* H-u64/H-i64 (Rust reference, "Arithmetic and Logical Binary Operators", and
  the `u64`/`i64` method docs): `checked_*` returns `None` exactly when the
  exact result is outside the type's range; `wrapping_*` and `as` casts reduce
  modulo 2^N into the type; `/` and `%` truncate toward zero;
  `div_euclid`/`rem_euclid` are Euclidean (remainder in `[0, |b|)`).
* H-big (num-bigint `BigUint`/`BigInt`, num-integer `Integer`): each operation
  is the exact mathematical one; `BigInt` `/`, `%` and `div_rem` truncate toward
  zero ("truncated division"), `BigUint` ones are the Nat ones; `to_u64` and
  `to_i64` are `Some` exactly when the value fits.
* H-str (Rust reference, `str`, `char`): UTF-8 byte offsets; `is_char_boundary`.
-/

namespace HostRust

/-- A `u64` is a natural number below 2^64, an `i64` an integer in [-2^63, 2^63). -/
def U64 (x : Nat) : Prop := x < 2 ^ 64
def I64 (x : Int) : Prop := -(2 ^ 63 : Int) ≤ x ∧ x < 2 ^ 63

instance (x : Nat) : Decidable (U64 x) := inferInstanceAs (Decidable (x < 2 ^ 64))
instance (x : Int) : Decidable (I64 x) := inferInstanceAs (Decidable (_ ∧ _))

-- model: Rust `u64::checked_add`: `Some(x + y)` when it fits in a u64, else `None`.
def u64CheckedAdd (x y : Nat) : Option Nat := if x + y < 2 ^ 64 then some (x + y) else none
-- model: Rust `u64::checked_mul`: `Some(x * y)` when it fits in a u64, else `None`.
def u64CheckedMul (x y : Nat) : Option Nat := if x * y < 2 ^ 64 then some (x * y) else none
-- model: Rust `i64::checked_add`: `Some(x + y)` when it fits in an i64, else `None`.
def i64CheckedAdd (x y : Int) : Option Int := if I64 (x + y) then some (x + y) else none
-- model: Rust `i64::checked_sub`: `Some(x - y)` when it fits in an i64, else `None`.
def i64CheckedSub (x y : Int) : Option Int := if I64 (x - y) then some (x - y) else none
-- model: Rust `i64::checked_mul`: `Some(x * y)` when it fits in an i64, else `None`.
def i64CheckedMul (x y : Int) : Option Int := if I64 (x * y) then some (x * y) else none
-- model: Rust `i64::checked_neg`: `Some(-x)` when it fits in an i64 (`None` for i64::MIN).
def i64CheckedNeg (x : Int) : Option Int := if I64 (-x) then some (-x) else none
-- model: Rust `i64::checked_div_euclid`: `None` when y = 0 or the quotient overflows (MIN / -1), else the Euclidean quotient (`a = b*q + r`, `0 ≤ r < |b|`).
def i64CheckedDivEuclid (x y : Int) : Option Int :=
  if y = 0 then none else if I64 (x / y) then some (x / y) else none
-- model: Rust `i64::checked_rem_euclid`: `None` when y = 0 or MIN % -1 overflows, else the Euclidean remainder in [0, |b|).
def i64CheckedRemEuclid (x y : Int) : Option Int :=
  if y = 0 ∨ ¬ I64 (x / y) then none else some (x % y)
-- model: Rust `i64::unsigned_abs`: |x| as a u64.
def i64UnsignedAbs (x : Int) : Nat := x.natAbs

def u32TryFrom (x : Nat) : Option Nat := if x < 2 ^ 32 then some x else none
-- model: Rust `i64::try_from(u64)`: `Ok` iff the value is below 2^63.
def i64TryFromU64 (x : Nat) : Option Int := if x < 2 ^ 63 then some (x : Int) else none
-- model: Rust `u64::try_from(i64)`: `Ok` iff the value is nonnegative.
def u64TryFromI64 (x : Int) : Option Nat := if 0 ≤ x then some x.toNat else none
-- model: num-bigint `BigUint` `+ - * / %` and `pow`: exact Nat operations (`-` is only called when a > b; `/`,`%` only with b ≠ 0).
def bigUAdd (x y : Nat) : Nat := x + y
def bigUSub (x y : Nat) : Nat := x - y
def bigUMul (x y : Nat) : Nat := x * y
def bigUDiv (x y : Nat) : Nat := x / y
def bigURem (x y : Nat) : Nat := x % y
-- model: num-bigint `BigUint::to_u64`: `Some(x)` iff x < 2^64.
def bigUToU64 (x : Nat) : Option Nat := if x < 2 ^ 64 then some x else none
-- model: num-bigint `BigUint::iter_u64_digits().next()`: the least significant 64-bit digit (none for zero).
def bigULowDigit (x : Nat) : Option Nat := if x = 0 then none else some (x % 2 ^ 64)

-- model: num-bigint `BigInt` `+ - * neg`: exact.
def bigAdd (x y : Int) : Int := x + y
def bigSub (x y : Int) : Int := x - y
def bigMul (x y : Int) : Int := x * y
def bigNeg (x : Int) : Int := -x
-- model: num-bigint `BigInt::abs`: |x|.
def bigAbs (x : Int) : Int := (x.natAbs : Int)
-- model: num-integer `Integer::div_rem` on `BigInt`: truncated division, `(x / y, x % y)` with the sign of x (the remainder has the dividend's sign, like Rust's `/` and `%`).
def bigDivRem (x y : Int) : Int × Int := (x.tdiv y, x.tmod y)
-- model: num-bigint `BigInt` `%`: truncated remainder with the sign of the dividend.
def bigRem (x y : Int) : Int := x.tmod y
-- model: num-bigint `BigInt::to_i64`: `Some(x)` iff x is in [-2^63, 2^63).
def bigToI64 (x : Int) : Option Int := if I64 x then some x else none
-- model: num-bigint `BigInt::to_biguint`: `Some(x)` iff x ≥ 0.
def bigToBigUint (x : Int) : Option Nat := if 0 ≤ x then some x.toNat else none
-- model: num-bigint `BigInt::magnitude`: |x| as a BigUint.
def bigMagnitude (x : Int) : Nat := x.natAbs
end HostRust
