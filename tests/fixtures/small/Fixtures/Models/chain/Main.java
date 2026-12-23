import java.math.BigInteger;
import tests.fixtures.small.fixtures.models.g.Api;

public class Main {
  public static void main(String[] args) {
    for (var n : new BigInteger[] {BigInteger.ZERO, BigInteger.valueOf(7), BigInteger.TWO.pow(70)}) {
      System.out.println(Api.twiceScore(n));
      System.out.println(tests.fixtures.small.fixtures.models.h.Api.bumpedScore(n));
      System.out.println(tests.fixtures.small.fixtures.models.i.Api.inside(n));
    }
  }
}
