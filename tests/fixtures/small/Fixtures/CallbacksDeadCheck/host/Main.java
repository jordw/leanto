import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;
import java.util.function.BiFunction;
import java.util.function.Function;
import tests.fixtures.small.fixtures.CallbacksDead;

public class Main {
  static BigInteger n(long v) { return BigInteger.valueOf(v); }
  static List<String> log = new ArrayList<>();

  static final Function<BigInteger, BigInteger> f = x -> { log.add("f " + x); return x.multiply(n(3)).add(n(1)); };
  static final BiFunction<BigInteger, BigInteger, BigInteger> h = (a, b) -> { log.add("h " + a + " " + b); return a.multiply(n(10)).add(b); };
  static final Function<BigInteger, Boolean> p = x -> { log.add("p " + x); return x.mod(n(2)).signum() == 0; };

  static void report(String what, String value) {
    System.out.println(what + " " + value + " | " + String.join("; ", log));
    log.clear();
  }

  public static void main(String[] args) {
    report("unusedLet small", "" + CallbacksDead.unusedLet(f, n(4)));
    report("unusedLet large", "" + CallbacksDead.unusedLet(f, n(8)));
    report("oneBranch even", "" + CallbacksDead.oneBranch(p, f, n(2)));
    report("oneBranch odd", "" + CallbacksDead.oneBranch(p, f, n(3)));
  }
}
