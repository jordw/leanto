import Leanto.Bounded

/-!
# Host model for `Leanto/Backend/TypeScript/rt.ts`: ECMAScript `bigint` and `number`

Everything here is *trusted*: a clause of the host's specification, stated as
a Lean definition or a structure field, never proved. `Leanto/Backend/TypeScript/TS.lean`
transcribes the runtime over this model and proves it equal to Lean's
primitives. The H-clauses the proofs use:

* H1 `bigint` `+`, `-`, `*` are exact and unbounded: the mathematical value of
  the operation (ECMAScript, the `BigInt::add`, `BigInt::subtract`,
  `BigInt::multiply` operations). Modelled as `Int`'s `+`, `-`, `*`.
* H2 `bigint` `/` is the quotient truncated toward zero, and `%` has the sign of
  the dividend (ECMAScript, `BigInt::divide` and `BigInt::remainder`). Both
  throw on a zero divisor in JavaScript; the runtime tests for zero first, so
  the model's value at zero is never reached. Modelled as `Int.tdiv`/`Int.tmod`.
* H3 `BigInt.asUintN(b, x)` is `x` modulo `2^b` in `[0, 2^b)`; `BigInt.asIntN(b, x)`
  is the same residue in `[-2^(b-1), 2^(b-1))` (ECMAScript, the `BigInt.asUintN`
  and `BigInt.asIntN` built-ins). Used by the printed wrap-around forms.
* H4 `number` arithmetic is IEEE 754 binary64 with round-to-nearest-ties-to-even
  (ECMAScript, the Number type's arithmetic operations: they return the IEEE
  result). The model reaches only integer values; see `Binary64`.
* H5 `number` `%` is the exact remainder truncated toward zero, which is
  exact for IEEE binary64 (ECMAScript, `Number::remainder`, IEEE 754 §5.3.1).
  Modelled as `Int.tmod` on the integer values.
* H6 `Number(bigint)` is the IEEE rounding of the integer, as H4.

Simplification, stated: JavaScript's `-0` is identified with `0`. The runtime's
`x + 0` (in `sat53`) normalises `-0`; both are the same integer here, and
equal under `===`.
-/

namespace Correctness.Runtime.HostTS

/-- H3: `BigInt.asUintN(bits, x)`. -/
def asUintN (bits : Nat) (x : Int) : Int := x % (2 ^ bits : Int)

/-- H4: IEEE 754 binary64 round-to-nearest, on the integer-valued results this
model produces (an exact integer result is rounded; `rnd` is that rounding).
The three fields are consequences of IEEE 754's rules, not computed here:
* `exact`: every integer of magnitude at most 2^53 is representable, so
  rounding returns it (IEEE 754-2019 §3.4: a binary64 significand has 53 bits);
* `up`/`down`: rounding is monotone (§4.3) and 2^53 is representable, so a
  result beyond 2^53 rounds to a value at least 2^53 (and symmetrically). -/
structure Binary64 where
  rnd : Int → Int
  exact : ∀ x : Int, -9007199254740992 ≤ x → x ≤ 9007199254740992 → rnd x = x
  up : ∀ x : Int, 9007199254740992 < x → 9007199254740992 ≤ rnd x
  down : ∀ x : Int, x < -9007199254740992 → rnd x ≤ -9007199254740992

/-- `MAX_SAFE_INTEGER`, the bound of `Nat53`/`Int53` (`2^53 - 1`). -/
def max53 : Int := 9007199254740991

end Correctness.Runtime.HostTS
