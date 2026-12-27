import java.math.BigInteger;
import java.util.List;
import java.util.function.Function;
import tests.fixtures.small.fixtures.CallbacksDecide;

public class Main {
  static BigInteger n(long v) { return BigInteger.valueOf(v); }
  static int calls = 0;

  // the functions of Answers.lean, each counting its calls; the same lines
  static final Function<BigInteger, BigInteger> score = x -> { calls++; return x.multiply(n(3)).add(n(1)); };
  static final Function<BigInteger, String> name = x -> { calls++; return "n" + x; };

  static void report(String what, Object value) {
    System.out.println(what + " " + value + " calls " + calls);
    calls = 0;
  }

  public static void main(String[] args) {
    report("atLeast", CallbacksDecide.atLeast(score, n(10), n(3)));
    report("atLeast not", CallbacksDecide.atLeast(score, n(11), n(3)));
    report("within", CallbacksDecide.within(score, n(4), n(9), n(1), n(3)));
    report("within not", CallbacksDecide.within(score, n(5), n(9), n(1), n(3)));
    report("same", CallbacksDecide.same(name, n(12), "n12"));
    report("same not", CallbacksDecide.same(name, n(12), "n1"));
    report("count", CallbacksDecide.count(score, n(5), List.of(n(1), n(2), n(3), n(4))));
  }
}
