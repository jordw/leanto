import java.math.BigInteger;
import java.util.List;
import java.util.function.BiFunction;
import java.util.function.Function;
import tests.fixtures.small.fixtures.Callbacks;

public class Main {
  static BigInteger n(long v) { return BigInteger.valueOf(v); }
  static int calls = 0;

  // the functions of CallbacksCheck, each counting its calls; the same lines as Answers.lean
  static final Function<BigInteger, BigInteger> f = x -> { calls++; return x.multiply(n(3)).add(n(1)); };
  static final BiFunction<BigInteger, BigInteger, BigInteger> g = (a, b) -> { calls++; return a.multiply(n(10)).add(b); };
  static final Function<BigInteger, Boolean> even = x -> { calls++; return x.mod(n(2)).signum() == 0; };
  static final Function<BigInteger, String> name = x -> { calls++; return "n" + x; };
  static final Function<BigInteger, BigInteger> neg = x -> { calls++; return n(7).subtract(x); };

  static void report(String what, String value) {
    System.out.println(what + " " + value + " calls " + calls);
    calls = 0;
  }

  public static void main(String[] args) {
    report("twice", "" + Callbacks.twice(f, n(5)));
    report("combine", "" + Callbacks.combine(g, n(2), n(3)));
    report("pick", "" + Callbacks.pick(even, n(4), n(7)) + Callbacks.pick(even, n(5), n(7)));
    report("label", Callbacks.label(name, n(12)));
    report("sumMapped", "" + Callbacks.sumMapped(f, List.of(n(1), n(2), n(3), n(4))));
    report("iterate", "" + Callbacks.iterate(f, n(4), n(1)));
    report("shift", Callbacks.shift(neg, "v=", n(10)));
    report("shift negative", Callbacks.shift(neg, "v=", n(30)));
  }
}
