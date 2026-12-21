import java.math.BigInteger;
import java.util.List;
import leanto.Rt;
import tests.fixtures.small.fixtures.NestedOption;

public class Main {
  static String show(Rt.Some<BigInteger> x) {
    if (x == null) return "none";
    return x.val() == null ? "some none" : "some (some " + x.val() + ")";
  }

  static String showList(Rt.Some<Rt.Array<String>> x) {
    if (x == null) return "none";
    return x.val() == null ? "some none" : "some (some [" + String.join(",", x.val()) + "])";
  }

  public static void main(String[] args) {
    // none, some none, some (some 5): three different values, none of them collapsed
    List<Rt.Some<BigInteger>> inputs = java.util.Arrays.asList(null, new Rt.Some<BigInteger>(null), new Rt.Some<>(BigInteger.valueOf(5)));
    for (Rt.Some<BigInteger> x : inputs) System.out.println(NestedOption.code(NestedOption.keep(x)) + " " + show(NestedOption.keep(x)));
    for (int k = 0; k < 3; k++) System.out.println(showList(NestedOption.wrap(List.of("a", "b"), BigInteger.valueOf(k))));
  }
}
