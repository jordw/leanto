import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;
import java.util.function.BiFunction;
import java.util.function.Function;
import tests.fixtures.small.fixtures.CallbacksOrder;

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
    report("argOrder", "" + CallbacksOrder.argOrder(f, h, n(1), n(2)));
    report("sumOrder", "" + CallbacksOrder.sumOrder(f, n(1), n(2)));
    report("andOrder 0 1", "" + CallbacksOrder.andOrder(p, n(0), n(1)));
    report("andOrder 1 0", "" + CallbacksOrder.andOrder(p, n(1), n(0)));
    report("orOrder 0 1", "" + CallbacksOrder.orOrder(p, n(0), n(1)));
    report("orOrder 1 0", "" + CallbacksOrder.orOrder(p, n(1), n(0)));
    report("ifOrder 2", "" + CallbacksOrder.ifOrder(p, f, n(2)));
    report("ifOrder 3", "" + CallbacksOrder.ifOrder(p, f, n(3)));
    report("condOrder 2 4", "" + CallbacksOrder.condOrder(p, f, n(2), n(4)));
    report("condOrder 2 3", "" + CallbacksOrder.condOrder(p, f, n(2), n(3)));
    report("condOrder 1 4", "" + CallbacksOrder.condOrder(p, f, n(1), n(4)));
    report("matchOrder succ", "" + CallbacksOrder.matchOrder(f, n(5)));
    report("matchOrder zero", "" + CallbacksOrder.matchOrder(f, n(0)));
    report("letOrder", "" + CallbacksOrder.letOrder(f, n(1), n(2)));
    report("nested", "" + CallbacksOrder.nested(f, h, n(1), n(2)));
    report("mapSum", "" + CallbacksOrder.mapSum(f, List.of(n(1), n(2), n(3))));
    report("foldrOrder", "" + CallbacksOrder.foldrOrder(h, List.of(n(1), n(2), n(3))));
    report("foldTwice", "" + CallbacksOrder.foldTwice(h, List.of(n(1), n(2), n(3))));
    report("foldFirsts", "" + CallbacksOrder.foldFirsts(f, List.of(n(1), n(2), n(3))));
    report("filterCount", "" + CallbacksOrder.filterCount(p, List.of(n(1), n(2), n(3), n(4))));
    report("recList", "" + CallbacksOrder.recList(f, List.of(n(1), n(2), n(3))));
    report("spec", "" + CallbacksOrder.spec(f, n(1)));
    report("viaBranch even", "" + CallbacksOrder.viaBranch(p, f, n(2)));
    report("viaBranch odd", "" + CallbacksOrder.viaBranch(p, f, n(3)));
  }
}
