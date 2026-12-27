import java.math.BigInteger;
import java.util.Arrays;
import leanto.Rt;
import tests.fixtures.small.fixtures.RecursiveTwoTypes;
import tests.fixtures.small.fixtures.RecursiveTwoTypes.*;

public class Main {
  static BigInteger n(long k) { return BigInteger.valueOf(k); }

  static <A> Tree<A> node(Tree<A> l, A key, Tree<A> r) { return new Tree.Node<>(l, key, r); }

  static void refused(String what, Runnable f) {
    try {
      f.run();
    } catch (IllegalArgumentException | ClassCastException e) {
      return;
    }
    throw new AssertionError("not refused: " + what);
  }

  public static void main(String[] args) {
    var ints = new Tree.Leaf<BigInteger>();
    var texts = new Tree.Leaf<String>();
    System.out.println(RecursiveTwoTypes.sumTree(node(node(ints, n(7), ints), n(3), ints)));
    System.out.println(RecursiveTwoTypes.joinTree(node(node(texts, "a", texts), "b", texts)));
    System.out.println(RecursiveTwoTypes.sumAll(Rt.Array.copyOf(Arrays.asList(node(ints, n(4), ints), ints, node(ints, n(5), ints)))));
    System.out.println(RecursiveTwoTypes.sumWood(new Wood<>("oak", node(ints, n(6), ints))));
    System.out.println(RecursiveTwoTypes.joinWood(new Wood<>("oak", node(texts, "s", texts))));

    for (BigInteger bad : new BigInteger[] {n(-1), null}) {
      var tree = node(ints, bad, ints);
      refused("sumTree " + bad, () -> RecursiveTwoTypes.sumTree(tree));
      refused("sumAll " + bad, () -> RecursiveTwoTypes.sumAll(Rt.Array.copyOf(Arrays.asList(ints, tree))));
      refused("sumWood " + bad, () -> RecursiveTwoTypes.sumWood(new Wood<>("oak", tree)));
    }
    for (String bad : new String[] {"\ud800", null}) {
      var tree = node(texts, bad, texts);
      refused("joinTree " + bad, () -> RecursiveTwoTypes.joinTree(tree));
      refused("joinWood " + bad, () -> RecursiveTwoTypes.joinWood(new Wood<>("oak", tree)));
    }
  }
}
