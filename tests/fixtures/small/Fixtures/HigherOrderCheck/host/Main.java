import java.math.BigInteger;
import tests.fixtures.small.fixtures.HigherOrder;

public class Main {
  static BigInteger n(long x) {
    return BigInteger.valueOf(x);
  }

  public static void main(String[] args) {
    for (long x : new long[] {0, 3, 7}) {
      System.out.println("withDef=" + HigherOrder.withDef(n(x)));
      System.out.println("withLambda=" + HigherOrder.withLambda(n(x)));
      System.out.println("withTwo=" + HigherOrder.withTwo(n(x)));
      System.out.println("nested=" + HigherOrder.nested(n(x)));
    }
    for (long[] p : new long[][] {{2, 5}, {0, 4}}) {
      System.out.println("withPartial=" + HigherOrder.withPartial(n(p[0]), n(p[1])));
    }
    for (long[] p : new long[][] {{2, 9, 5}, {9, 2, 5}, {1, 8, 0}}) {
      System.out.println("withChosen=" + HigherOrder.withChosen(n(p[0]), n(p[1]), n(p[2])));
    }
    for (long[] p : new long[][] {{0, 5, 2}, {3, 5, 2}}) {
      System.out.println("iterated=" + HigherOrder.iterated(n(p[0]), n(p[1]), n(p[2])));
    }
    for (long[] p : new long[][] {{3, 5}, {1, 0}}) {
      System.out.println("iteratedDef=" + HigherOrder.iteratedDef(n(p[0]), n(p[1])));
    }
  }
}
