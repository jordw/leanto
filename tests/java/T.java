// Shorthands for the tests: Lean naturals are BigIntegers.
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;

final class T {
  private T() {}

  static BigInteger n(long v) {
    return BigInteger.valueOf(v);
  }

  static List<BigInteger> ns(long... vs) {
    List<BigInteger> out = new ArrayList<>();
    for (long v : vs) out.add(BigInteger.valueOf(v));
    return List.copyOf(out);
  }

  static BigInteger pow2(int k) {
    return BigInteger.ONE.shiftLeft(k);
  }
}
