import java.math.BigInteger;
import java.util.List;
import java.util.function.BiFunction;
import java.util.function.Function;
import tests.fixtures.small.fixtures.Callbacks;

public class Main {
  static BigInteger n(long v) { return BigInteger.valueOf(v); }

  // the same functions as Answers.lean's: f x = 3 x + 1, g a b = 10 a + b, even, name n = "n" ++ n, neg x = 7 - x
  static final Function<BigInteger, BigInteger> f = x -> x.multiply(n(3)).add(n(1));
  static final BiFunction<BigInteger, BigInteger, BigInteger> g = (a, b) -> a.multiply(n(10)).add(b);
  static final Function<BigInteger, Boolean> even = x -> x.mod(n(2)).signum() == 0;
  static final Function<BigInteger, String> name = x -> "n" + x;
  static final Function<BigInteger, BigInteger> neg = x -> n(7).subtract(x);

  public static void main(String[] args) {
    System.out.println("twice " + Callbacks.twice(f, n(5)));
    System.out.println("combine " + Callbacks.combine(g, n(2), n(3)));
    System.out.println("pick " + Callbacks.pick(even, n(4), n(7)) + " " + Callbacks.pick(even, n(5), n(7)));
    System.out.println("label " + Callbacks.label(name, n(12)));
    System.out.println("sumMapped " + Callbacks.sumMapped(f, List.of(n(1), n(2), n(3), n(4))));
    System.out.println("iterate " + Callbacks.iterate(f, n(4), n(1)));
    System.out.println("shift " + Callbacks.shift(neg, "v=", n(10)) + " " + Callbacks.shift(neg, "v=", n(3)));
  }
}
