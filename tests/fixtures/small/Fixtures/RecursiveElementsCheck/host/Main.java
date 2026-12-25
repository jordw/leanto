import java.math.BigInteger;
import java.util.Arrays;
import leanto.Rt;
import tests.fixtures.small.fixtures.RecursiveElements;
import tests.fixtures.small.fixtures.RecursiveElements.*;

public class Main {
  static BigInteger n(long k) { return BigInteger.valueOf(k); }

  static <A> Rt.Array<A> of(A[] xs) { return Rt.Array.copyOf(Arrays.asList(xs)); }

  static void refused(String what, Runnable f) {
    try {
      f.run();
    } catch (IllegalArgumentException | ClassCastException e) {
      return;
    }
    throw new AssertionError("not refused: " + what);
  }

  public static void main(String[] args) {
    var ints = new Ints.Leaf<BigInteger>();
    var flags = new Flags.Leaf<Boolean>();
    var points = new Points.Leaf<Point>();
    var small = new Small.Leaf<Long>();
    System.out.println(RecursiveElements.sumInts(new Ints.Node<>(new Ints.Node<>(ints, n(-7), ints), n(3), ints)));
    System.out.println(RecursiveElements.anyFlag(new Flags.Node<>(flags, false, flags)) + " " + RecursiveElements.anyFlag(new Flags.Node<>(flags, true, flags)));
    System.out.println(RecursiveElements.sumPoints(new Points.Node<>(points, new Point(n(4)), new Points.Node<>(points, new Point(n(5)), points))));
    System.out.println(RecursiveElements.sumSmall(new Small.Node<>(small, 255L, new Small.Node<>(small, 2L, small))));
    System.out.println(RecursiveElements.sumBag(new Bag.Node<>(new Bag.Leaf<>(of(new BigInteger[] {n(1), n(2)})), new Bag.Leaf<>(of(new BigInteger[] {})))));

    // a tree of anything, which a cast would pass for one of the type that the function takes
    for (Object bad : new Object[] {"x", null}) {
      var l = new Ints.Leaf<Object>();
      refused("Ints " + bad, () -> new Ints.Node<Object>(l, bad, l));
      refused("Flags " + bad, () -> new Flags.Node<Object>(new Flags.Leaf<>(), bad, new Flags.Leaf<>()));
      refused("Points " + bad, () -> new Points.Node<Object>(new Points.Leaf<>(), bad, new Points.Leaf<>()));
      refused("Small " + bad, () -> new Small.Node<Object>(new Small.Leaf<>(), bad, new Small.Leaf<>()));
      refused("Bag " + bad, () -> new Bag.Leaf<Object>(of(new Object[] {n(1), bad})));
    }
    refused("Small 256", () -> new Small.Node<>(small, 256L, small));
    refused("Bag -1", () -> new Bag.Leaf<>(of(new BigInteger[] {n(-1)})));
  }
}
