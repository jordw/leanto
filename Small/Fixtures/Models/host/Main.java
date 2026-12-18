import java.math.BigInteger;
import java.util.List;

public class Main {
  public static void main(String[] args) {
    // One Decision type, from B's API, passed into A's API.
    var d = new small.fixtures.models.b.Api.Decision(BigInteger.valueOf(7),
        List.of(BigInteger.ONE, BigInteger.valueOf(2), BigInteger.valueOf(3)));
    System.out.println(small.fixtures.models.a.Api.score(d));
    System.out.println(small.fixtures.models.b.Api.total(d));
    System.out.println(small.fixtures.models.a.Api.bumped(d).amount());
  }
}
