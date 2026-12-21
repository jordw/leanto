import java.math.BigInteger;

public class Main {
  public static void main(String[] args) {
    // One Decision type, from B's API, passed into A's API.
    var d = new tests.fixtures.small.fixtures.models.b.Api.Decision(BigInteger.valueOf(7),
        leanto.Rt.Array.of(BigInteger.ONE, BigInteger.valueOf(2), BigInteger.valueOf(3)));
    System.out.println(tests.fixtures.small.fixtures.models.a.Api.score(d));
    System.out.println(tests.fixtures.small.fixtures.models.b.Api.total(d));
    System.out.println(tests.fixtures.small.fixtures.models.a.Api.bumped(d).amount());
  }
}
