/-!
# Host model for the Rust runtime: Rust's integers, `char`/`str`, and num-bigint (trusted)

Every definition here is an *H-clause*: an assumption about the host, not a
proof. Each is marked `-- model:` and cites the text it stands for.
`Correctness/Runtime/Rust.lean` and `RustStd.lean` prove the runtime's functions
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
-- model: Rust `u64::checked_pow`: `Some(x ^ e)` when it fits in a u64, else `None`.
def u64CheckedPow (x e : Nat) : Option Nat := if x ^ e < 2 ^ 64 then some (x ^ e) else none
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

-- model: Rust reference "Operator expressions", `x as u8/u16/u32` from a u64: the value modulo 2^N.
def u64AsUN (w : Nat) (x : Nat) : Nat := x % 2 ^ w
-- model: Rust reference `x as i8/i16/i32/i64` from a u64: the low N bits reinterpreted as two's complement, the residue modulo 2^N in [-2^(N-1), 2^(N-1)).
def u64AsIN (w : Nat) (x : Nat) : Int := (x : Int).bmod (2 ^ w)
-- model: Rust reference `x as i8/i16/i32` from an i64: truncation to the low N bits, two's complement.
def i64AsIN (w : Nat) (x : Int) : Int := x.bmod (2 ^ w)

-- model: Rust `i8/i16/i32/i64::wrapping_mul`: the exact product reduced two's complement into the type (the residue modulo 2^N in [-2^(N-1), 2^(N-1))).
def wrappingMulN (w : Nat) (x y : Int) : Int := (x * y).bmod (2 ^ w)

-- model: Rust `u64` `>>` and `<<` by a shift s < 64: `>>` is x / 2^s, `<<` is x * 2^s reduced modulo 2^64.
def u64Shr (x s : Nat) : Nat := x / 2 ^ s
def u64Shl (x s : Nat) : Nat := (x * 2 ^ s) % 2 ^ 64
-- model: Rust `usize::try_from(u64)` and `u32::try_from(u64)`: `Ok` iff the value fits. The target is 64-bit (`usize` is 64 bits): H-usize.
def usizeTryFrom (x : Nat) : Option Nat := if x < 2 ^ 64 then some x else none
def u32TryFrom (x : Nat) : Option Nat := if x < 2 ^ 32 then some x else none
-- model: Rust `i64::try_from(u64)`: `Ok` iff the value is below 2^63.
def i64TryFromU64 (x : Nat) : Option Int := if x < 2 ^ 63 then some (x : Int) else none
-- model: Rust `u64::try_from(i64)`: `Ok` iff the value is nonnegative.
def u64TryFromI64 (x : Int) : Option Nat := if 0 ≤ x then some x.toNat else none
-- model: Rust `u64::leading_zeros`: the number of leading zero bits of a 64-bit word, 64 - bit length.
def u64LeadingZeros (x : Nat) : Nat := 64 - (if x = 0 then 0 else Nat.log2 x + 1)

-- model: Rust `u64` `&`, `|`, `^`: the bitwise operations on the two's-complement words, i.e. the Nat ones.
def u64And (x y : Nat) : Nat := x &&& y
def u64Or (x y : Nat) : Nat := x ||| y
def u64Xor (x y : Nat) : Nat := x ^^^ y

-- model: num-bigint `BigUint` bitwise `&`, `|`, `^`: the Nat ones (infinite precision, nonnegative).
def bigUAnd (x y : Nat) : Nat := x &&& y
def bigUOr (x y : Nat) : Nat := x ||| y
def bigUXor (x y : Nat) : Nat := x ^^^ y
-- model: num-bigint `BigUint` `+ - * / %` and `pow`: exact Nat operations (`-` is only called when a > b; `/`,`%` only with b ≠ 0).
def bigUAdd (x y : Nat) : Nat := x + y
def bigUSub (x y : Nat) : Nat := x - y
def bigUMul (x y : Nat) : Nat := x * y
def bigUDiv (x y : Nat) : Nat := x / y
def bigURem (x y : Nat) : Nat := x % y
def bigUPow (x : Nat) (e : Nat) : Nat := x ^ e
-- model: num-bigint `BigUint` `<<` and `>>` by a usize: multiply or floor-divide by 2^s.
def bigUShl (x s : Nat) : Nat := x * 2 ^ s
def bigUShr (x s : Nat) : Nat := x / 2 ^ s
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
-- model: num-bigint `BigInt` `&` with a mask m = 2^k - 1 (two's-complement semantics for a negative left operand): `x & m` is `x mod (m+1)`. Used only with such masks (sint_from_big).
def bigAndLowMask (x m : Int) : Int := x % (m + 1)
-- model: num-bigint `BigInt::to_u64`: `Some(x)` iff 0 ≤ x < 2^64.
def bigToU64 (x : Int) : Option Nat := if 0 ≤ x ∧ x < 2 ^ 64 then some x.toNat else none
-- model: num-bigint `BigUint::bits`/`BigUint::bit`: the bit length, and bit i of the value.
def bigUBits (x : Nat) : Nat := if x = 0 then 0 else Nat.log2 x + 1
def bigUBit (x i : Nat) : Bool := x.testBit i

end HostRust
