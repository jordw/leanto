import java.math.BigInteger;
import java.util.List;
import probe.Fns;

public class ProbeFns {
  static BigInteger n(long x) {
    return BigInteger.valueOf(x);
  }

  public static void main(String[] a) {
    Show.p(Fns.apply7(Fns::sum7));
    Show.p(Fns.partial7(Fns::sum7));
    Show.p(Fns.mapPartial(List.of(n(1), n(2))));
    Show.p(Fns.useAdder(List.of(n(1), n(2))));
    Show.p(Fns.curried(x -> y -> x.multiply(n(10)).add(y), List.of(n(1), n(2))));
    Show.p(Fns.runOp(new Fns.Op("sub", (x, y) -> x.compareTo(y) > 0 ? x.subtract(y) : BigInteger.ZERO), n(3), n(5)));
  }
}
