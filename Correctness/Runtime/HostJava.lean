import Correctness.Runtime.HostTS

/-!
# Host model for `runtime/java/leanto/rt/Rt.java`: `long` and `BigInteger`

Trusted: each H-clause is a clause of the Java specification or of the cited
javadoc, stated as a Lean definition, never proved. `Correctness/Runtime/Java.lean`
transcribes the runtime over this model and proves it equal to Lean's primitives.

* J1 `long` is a 64-bit two's-complement integer; `+`, `-`, `*` wrap modulo 2^64
  (JLS §4.2.1, §4.2.2: "integer operators do not indicate overflow"). `jlong x` is
  the `long` whose value is `x` modulo 2^64.
* J2 `long` `/` truncates toward zero, `%` has the sign of the dividend, and
  `Long.MIN_VALUE / -1` is `Long.MIN_VALUE` (JLS §15.17.2, §15.17.3).
  Division by zero throws; the runtime tests for it first.
* J3 `x >> n` on `long` is floor division by `2^n` (JLS §15.19, arithmetic shift).
* J4 `Math.multiplyHigh(a, b)` is the high 64 bits of the signed 128-bit product:
  `floor(a*b / 2^64)` (javadoc of `Math.multiplyHigh`).
* J5 `BigInteger` `+`, `-`, `*` are exact (javadoc). `divideAndRemainder` gives the
  quotient truncated toward zero and a remainder with the dividend's sign
  (javadoc). `mod(m)` for `m > 0` is the value in `[0, m)` (javadoc).
  `longValue()` keeps the low 64 bits (javadoc). `longValueExact()` returns the
  value when it fits (javadoc; the runtime checks the range before it is called).
  For a nonnegative `BigInteger`, `bitLength() < 64` iff the value is below `2^63`
  (javadoc of `bitLength`).
* J6 `Long.divideUnsigned(a, b)` and `Long.remainderUnsigned(a, b)` treat `a`
  and `b` as unsigned values, `a mod 2^64`, and return the result's bit pattern
  (javadoc). `Math.min`, `Math.max` on `long` are the order's min and max.
* J7 `(long) (byte) v`, `(long) (short) v`, `(long) (int) v` keep the low
  8, 16, 32 bits, sign-extended (JLS §5.1.3 narrowing, §5.1.2 widening). Modelled
  as `Correctness.Runtime.HostTS.asIntN`, which is that residue (H3 of HostTS).
-/

namespace Correctness.Runtime.HostJava

open Correctness.Runtime.HostTS

/-- J1: the `long` whose value is `x` modulo `2^64`. -/
def jlong (x : Int) : Int := (x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808

/-- J2: `long` division, `MIN / -1` overflowing to `MIN` (its value wraps). -/
def jdiv (a b : Int) : Int := jlong (a.tdiv b)

/-- J2: `long` remainder with the dividend's sign. -/
def jrem (a b : Int) : Int := a.tmod b

/-- J4: `Math.multiplyHigh`. -/
def multiplyHigh (a b : Int) : Int := (a * b) / 18446744073709551616

/-- J3: `x >> 63` on a `long`, arithmetic. -/
def shr63 (x : Int) : Int := x / 9223372036854775808

/-- J6: unsigned value of a `long`. -/
def unsignedOf (x : Int) : Int := x % 18446744073709551616

end Correctness.Runtime.HostJava
