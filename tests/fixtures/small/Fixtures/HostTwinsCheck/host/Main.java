import java.math.BigInteger;
import java.util.List;
import java.util.stream.Collectors;
import leanto.Rt;
import tests.fixtures.small.fixtures.HostTwins;
import tests.fixtures.small.fixtures.HostTwins.Step;
import tests.fixtures.small.fixtures.HostTwins.Trail;

public class Main {
  static BigInteger n(long v) { return BigInteger.valueOf(v); }

  static String ns(List<?> xs) { return xs.stream().map(Object::toString).collect(Collectors.joining(",")); }

  static String renderTrail(Trail<BigInteger> t) {
    return t.label() + "|" + ns(t.seen()) + "|" + (t.best() == null ? "-" : t.best());
  }

  static String renderRows(Trail<Rt.Array<BigInteger>> t) {
    return t.label() + "|" + t.seen().stream().map(Main::ns).collect(Collectors.joining(";"));
  }

  static String renderStep(Step<Rt.Array<String>, BigInteger, Rt.Array<BigInteger>> s) {
    if (s instanceof Step.Await<Rt.Array<String>, BigInteger, Rt.Array<BigInteger>> a) {
      return "await [" + ns(a.state()) + "] " + a.request();
    }
    return "done [" + ns(((Step.Done<Rt.Array<String>, BigInteger, Rt.Array<BigInteger>>) s).result()) + "]";
  }

  public static void main(String[] args) {
    Trail<BigInteger> t = HostTwins.extend(HostTwins.startTrail("x", List.of(n(1), n(2), n(3))), n(10));
    System.out.println(HostTwins.trailSum(t));
    System.out.println(renderTrail(t));
    System.out.println(HostTwins.trailSum(new Trail<BigInteger>("h", Rt.Array.of(n(7), n(8)), null)));
    System.out.println(HostTwins.trailRows(HostTwins.rowsOf(List.of(n(4), n(5)))));
    System.out.println(renderRows(HostTwins.rowsOf(List.of(n(4), n(5)))));
    System.out.println(HostTwins.trailRows(new Trail<Rt.Array<BigInteger>>("ab", Rt.Array.of(Rt.Array.of(n(1)), Rt.Array.of(n(2), n(3))), null)));
    var b = HostTwins.begin(List.of("p", "q"));
    System.out.println(renderStep(b));
    System.out.println(renderStep(HostTwins.advance(b, n(9))));
    System.out.println(ns(HostTwins.finish(HostTwins.advance(b, n(9)))));
    Step<Rt.Array<String>, BigInteger, Rt.Array<BigInteger>> done = new Step.Done<>(Rt.Array.of(n(5)));
    System.out.println(renderStep(HostTwins.advance(done, n(3))));
    System.out.println(renderStep(HostTwins.begin(List.of())));
    System.out.println(ns(HostTwins.finish(new Step.Done<Rt.Array<String>, BigInteger, Rt.Array<BigInteger>>(Rt.Array.of(n(1), n(2))))));
    System.out.println(HostTwins.encodeTrailOfNat(t));
    System.out.println(HostTwins.encodeStep(HostTwins.advance(b, n(9))));
    System.out.println(HostTwins.encodeTrailOfListNat(HostTwins.rowsOf(List.of(n(4), n(5)))));
  }
}
