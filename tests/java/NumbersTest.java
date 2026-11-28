// Int and fixed-width integers (Fixtures/Numbers.lean; port of
// tests/ts/numbers.test.ts). Expected values are Lean's:
// `#eval (-7 : Int) / 2 = -4`, `(-7 : Int) % 2 = 1`, and so on.
import static org.junit.jupiter.api.Assertions.assertEquals;

import fixtures.Numbers;
import java.util.List;
import leanto.rt.Pair;
import org.junit.jupiter.api.Test;

class NumbersTest {
  static Pair<java.math.BigInteger, java.math.BigInteger> p(long a, long b) {
    return new Pair<>(T.n(a), T.n(b));
  }

  @Test
  void intDivAndModAreEuclideanAndZeroSafe() {
    assertEquals(p(3, 1), Numbers.divMod(T.n(7), T.n(2)));
    assertEquals(p(-4, 1), Numbers.divMod(T.n(-7), T.n(2)));
    assertEquals(p(-3, 1), Numbers.divMod(T.n(7), T.n(-2)));
    assertEquals(p(4, 1), Numbers.divMod(T.n(-7), T.n(-2)));
    assertEquals(p(-2, 0), Numbers.divMod(T.n(-6), T.n(3)));
    assertEquals(p(0, 5), Numbers.divMod(T.n(5), T.n(0)));
    assertEquals(p(0, -5), Numbers.divMod(T.n(-5), T.n(0)));
  }

  @Test
  void intArithmeticAndConversions() {
    assertEquals(T.n(-3 + 8 - (3 - 4)), Numbers.intOps(T.n(3), T.n(4)));
    assertEquals(T.n(0), Numbers.clampToNat(T.n(-3)));
    assertEquals(T.n(3), Numbers.clampToNat(T.n(3)));
    assertEquals(T.n(7), Numbers.absDiff(T.n(3), T.n(10)));
    assertEquals(true, Numbers.isNeg(T.n(-1)));
    assertEquals(false, Numbers.isNeg(T.n(0)));
    assertEquals(T.ns(-1, 0, 1), List.of(Numbers.sign(T.n(-5)), Numbers.sign(T.n(0)), Numbers.sign(T.n(9))));
  }

  @Test
  void uintNWrapsModulo2ToTheN() {
    // UInt64 values are their bit pattern in a long: 2^63 is Long.MIN_VALUE
    assertEquals(1L, Numbers.wrap64(Long.MIN_VALUE, 2L));
    assertEquals(0L, Numbers.wrap64(-1L /* 2^64 - 1 */, 1L));
    assertEquals(254L, Numbers.wrap8(3L, 5L));
    assertEquals(((0xFFFFFFFFL << 5) & 0xFFFFFFFFL) ^ ((0xFFFFFFFFL >>> 3) & 0xFFFFL), Numbers.mix(0xFFFFFFFFL));
    assertEquals(T.n(256), Numbers.u8ToNat(255L));
    assertEquals(70_000L % 65_536L, Numbers.natToU16(T.n(70_000)));
    assertEquals(new Pair<>(0L, 7L), Numbers.udiv(7L, 0L));
  }
}
