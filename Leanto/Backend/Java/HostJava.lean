/-!
# Host model for `Leanto/Backend/Java/Rt.java`: `long` and `BigInteger`

Trusted: each J-clause is a clause of the Java specification or of the cited
javadoc, stated as a Lean definition, never proved. `Leanto/Backend/Java/Java.lean`
transcribes the runtime over this model and proves it equal to Lean's primitives.

* J1 `long` is a 64-bit two's-complement integer; `+`, `-`, `*` wrap modulo 2^64
  (JLS §4.2.1, §4.2.2). `jlong x` is the `long` whose value is `x` modulo 2^64.
* J2 `long` `/` truncates toward zero, `%` has the sign of the dividend, and
  `Long.MIN_VALUE / -1` is `Long.MIN_VALUE` (JLS §15.17.2, §15.17.3).
  Division by zero throws; the runtime tests for it first.
* J5 `BigInteger` `+`, `-`, `*` are exact (javadoc). `divideAndRemainder` gives the
  quotient truncated toward zero and a remainder with the dividend's sign.
  `mod(m)` for `m > 0` is the value in `[0, m)`. For a nonnegative `BigInteger`,
  `bitLength() < 64` iff the value is below `2^63`.
-/

namespace Correctness.Runtime.HostJava

/-- J1: the `long` whose value is `x` modulo `2^64`. -/
def jlong (x : Int) : Int := (x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808

/-- J2: `long` division, `MIN / -1` overflowing to `MIN` (its value wraps). -/
def jdiv (a b : Int) : Int := jlong (a.tdiv b)

/-- J2: `long` remainder with the dividend's sign. -/
def jrem (a b : Int) : Int := a.tmod b

end Correctness.Runtime.HostJava
