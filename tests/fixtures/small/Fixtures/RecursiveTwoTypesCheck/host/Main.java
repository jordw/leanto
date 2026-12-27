import java.math.BigInteger;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import leanto.Rt;
import tests.fixtures.small.fixtures.RecursiveTwoTypes;
import tests.fixtures.small.fixtures.RecursiveTwoTypes.*;

public class Main {
  static BigInteger n(long k) { return BigInteger.valueOf(k); }

  static Rt.Array<BigInteger> nats(BigInteger... xs) { return Rt.Array.copyOf(Arrays.asList(xs)); }

  static <A> Rose<A> rose(A key, List<Rose<A>> more) { return new Rose<>(key, Rt.Array.copyOf(more)); }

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
    System.out.println(RecursiveTwoTypes.sumWood(new Wood<>("oak", node(ints, n(6), ints), nats(n(1)))));
    System.out.println(RecursiveTwoTypes.joinWood(new Wood<>("oak", node(texts, "s", texts), nats(n(1)))));
    System.out.println(RecursiveTwoTypes.ring(new Wood<>("oak", ints, nats(n(8), n(9))), n(1)));
    var last = new Page.Last<BigInteger>();
    System.out.println(RecursiveTwoTypes.moreNumber(new Page.Sheet<>(last, n(1), nats(n(5), n(6)), nats(n(7), n(8))), n(1)) + " "
      + RecursiveTwoTypes.moreText(new Page.Sheet<>(new Page.Last<String>(), "k", Rt.Array.copyOf(List.of("a", "b")), nats()), n(1)));
    System.out.println(RecursiveTwoTypes.rootRing(node(new Tree.Leaf<>(), new Wood<>("oak", ints, nats(n(8), n(9))), new Tree.Leaf<>()), n(1)));
    var lit = new Expr.Lit<>("a");
    System.out.println(RecursiveTwoTypes.exprNumber(new Expr.Lit<>(n(4))) + " " + RecursiveTwoTypes.exprText(new Expr.Add<>(lit, lit)) + " "
      + RecursiveTwoTypes.binNumber(new Bin.Tip<>(nats(n(3), n(4))), n(1)) + " " + RecursiveTwoTypes.binText(new Bin.One<>("x", new Bin.Tip<>(nats()))));
    System.out.println(RecursiveTwoTypes.shelfSize(new Shelf(Rt.Array.copyOf(Arrays.asList(null, ints)), n(2))));
    System.out.println(RecursiveTwoTypes.rootNumber(rose(n(1), List.of(rose(n(2), List.of())))) + " " + RecursiveTwoTypes.rootText(rose("r", List.of(rose("s", List.of())))));
    var here = new PathCore.Here<BigInteger>();
    var hereText = new PathCore.Here<String>();
    System.out.println(RecursiveTwoTypes.firstNumber(new PathCore.Step<>(n(3), here)) + " " + RecursiveTwoTypes.firstText(new PathCore.Step<>("t", hereText)) + " "
      + RecursiveTwoTypes.firstLength(new Path.Step<>(nats(n(1), n(2)), new Path.Here<>())));

    for (BigInteger bad : new BigInteger[] {n(-1), null}) {
      var tree = node(ints, bad, ints);
      refused("sumTree " + bad, () -> RecursiveTwoTypes.sumTree(tree));
      refused("rootNumber " + bad, () -> RecursiveTwoTypes.rootNumber(rose(bad, List.of())));
      refused("firstNumber " + bad, () -> RecursiveTwoTypes.firstNumber(new PathCore.Step<>(bad, here)));
      refused("moreNumber " + bad, () -> RecursiveTwoTypes.moreNumber(new Page.Sheet<>(last, bad, nats(), nats()), n(0)));
      refused("sumWood " + bad, () -> RecursiveTwoTypes.sumWood(new Wood<>("oak", tree, nats())));
    }
    for (String bad : new String[] {"\ud800", null}) {
      var tree = node(texts, bad, texts);
      refused("joinTree " + bad, () -> RecursiveTwoTypes.joinTree(tree));
      refused("rootText " + bad, () -> RecursiveTwoTypes.rootText(rose(bad, List.of())));
      refused("firstText " + bad, () -> RecursiveTwoTypes.firstText(new PathCore.Step<>(bad, hereText)));
      refused("joinWood " + bad, () -> RecursiveTwoTypes.joinWood(new Wood<>("oak", tree, nats())));
    }
    // what a value is made of is looked at where it is made
    refused("Node", () -> node(null, n(1), ints));
    refused("Wood", () -> new Wood<BigInteger>("oak", null, nats()));
    refused("Step", () -> new PathCore.Step<>(n(1), null));

    // and an array inside of one isn't gone through again by each function
    Tree<BigInteger> one = node(ints, n(1), ints);
    var shelf = new Shelf(Rt.Array.copyOf(Collections.nCopies(1_000_000, one)), n(2));
    var many = Rt.Array.copyOf(Collections.nCopies(1_000_000, n(1)));
    var page = new Page.Sheet<>(last, n(1), many, many);
    var wood = new Wood<>("oak", ints, many);
    var tips = new Bin.Tip<BigInteger>(many);
    int c = 0;
    for (Runnable call : new Runnable[] {() -> RecursiveTwoTypes.shelfSize(shelf), () -> RecursiveTwoTypes.moreNumber(page, n(5)), () -> RecursiveTwoTypes.ring(wood, n(5)), () -> RecursiveTwoTypes.binNumber(tips, n(5))}) {
      long least = Long.MAX_VALUE;
      for (int k = 0; k < 20; k++) {
        long t = System.nanoTime();
        for (int j = 0; j < 100; j++) call.run();
        least = Math.min(least, System.nanoTime() - t);
      }
      if (least > 5_000_000) throw new AssertionError("call " + c + " goes through the array: " + least);
      c++;
    }
  }
}
