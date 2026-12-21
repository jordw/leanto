import java.math.BigInteger;
import java.util.List;
import java.util.function.Function;
import java.util.function.Supplier;
import tests.fixtures.small.fixtures.Callbacks;

public class Main {
  // A host that breaks the callback's type. Generated code must stop with an error; returning is the bug.
  static void bad(String name, Supplier<Object> run) {
    try {
      Object r = run.get();
      System.out.println("WRONG " + name + ": returned " + r);
    } catch (RuntimeException e) {
      System.out.println("ok " + name + ": error");
    }
  }

  public static void main(String[] args) {
    BigInteger neg1 = BigInteger.valueOf(-1);
    BigInteger five = BigInteger.valueOf(5);
    bad("nat negative", () -> Callbacks.twice(x -> neg1, five));
    bad("nat sum negative", () -> Callbacks.sumMapped(x -> neg1, List.of(BigInteger.ONE, BigInteger.TWO)));
    bad("nat null", () -> Callbacks.twice(x -> null, five));
    bad("bool null", () -> Callbacks.pick(x -> null, five, five));
    bad("string null", () -> Callbacks.label(x -> null, five));
    bad("string a lone surrogate", () -> Callbacks.label(x -> "\ud800", five));
  }
}
