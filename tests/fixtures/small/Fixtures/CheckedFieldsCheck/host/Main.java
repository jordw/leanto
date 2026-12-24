import java.math.BigInteger;
import java.util.Arrays;
import java.util.List;
import leanto.Rt;
import tests.fixtures.small.fixtures.CheckedFields;
import tests.fixtures.small.fixtures.CheckedFields.*;

public class Main {
  static BigInteger n(long k) { return BigInteger.valueOf(k); }

  static Rt.Array<BigInteger> ns(long... ks) { return Rt.Array.copyOf(Arrays.stream(ks).mapToObj(BigInteger::valueOf).toList()); }

  @SafeVarargs
  static <A> Rt.Array<A> of(A... xs) { return Rt.Array.copyOf(Arrays.asList(xs)); }

  static void refused(String what, Runnable f) {
    try {
      f.run();
    } catch (IllegalArgumentException e) {
      return;
    }
    throw new AssertionError("not refused: " + what);
  }

  public static void main(String[] args) {
    System.out.println(CheckedFields.total(new Order(ns(1000, 500), of("a"))) + " " + CheckedFields.total(new Order(ns(), of())));
    System.out.println(CheckedFields.size(new Action.Pay(ns(1, 2))) + " " + CheckedFields.size(new Action.Log(ns(3, 4))) + " " + CheckedFields.size(new Action.Stop())
        + " " + CheckedFields.paid(List.of(new Action.Pay(ns(1, 2)), new Action.Stop(), new Action.Log(ns(5)))));
    Grid grid = new Grid(ns(1, 2, 3), n(4));
    System.out.println(CheckedFields.step(grid).at() + " " + CheckedFields.steps(grid, n(1000)).at() + " " + CheckedFields.sum(grid) + " " + CheckedFields.sum(CheckedFields.steps(grid, n(10))));
    Event add = new Event.Add(ns(1, 2), ns(7));
    System.out.println(CheckedFields.weigh(add) + " " + CheckedFields.weigh(CheckedFields.next(add)) + " " + CheckedFields.weigh(CheckedFields.next(new Event.Rows(of(ns(5, 6), ns()))))
        + " " + CheckedFields.weigh(CheckedFields.next(new Event.Grid(grid))));
    System.out.println(CheckedFields.weighAll(of(new Event.None(), new Event.Grid(grid), new Event.Rows(of(ns(), ns(1))), new Event.Add(ns(9), ns()))));
    System.out.println(CheckedFields.score(new Board(of(grid, CheckedFields.step(grid)), ns(1, 1), new Rt.Pair<>(n(3), ns(8)), grid))
        + " " + CheckedFields.score(new Board(of(), null, new Rt.Pair<>(n(0), ns()), null)));
    System.out.println(CheckedFields.count(new Box<>(n(1), ns(2, 3))) + " " + CheckedFields.letters(new Box<>("abc", of("d"))));
    System.out.println(CheckedFields.weighCrate(new Crate.Full<>(ns(1, 2), "abc")) + " " + CheckedFields.weighCrate(new Crate.Lists<>(ns(4, 5)))
        + " " + CheckedFields.weighCrate(new Crate.Empty<>()) + " " + CheckedFields.turn(new Tray<>(ns(7, 8), n(1))).turn());
    System.out.println(CheckedFields.weight(CheckedFields.flip(new Rope.Node(new Rope.Leaf(ns(1, 2)), new Rope.Leaf(ns())))));

    for (BigInteger bad : new BigInteger[] {n(-1), null}) {
      String at = " with " + bad;
      Rt.Array<BigInteger> xs = of(n(1), bad, n(2));
      refused("Order.items" + at, () -> new Order(xs, of()));
      refused("Action.Pay" + at, () -> new Action.Pay(xs));
      refused("Action.Log" + at, () -> new Action.Log(xs));
      refused("Grid: step" + at, () -> CheckedFields.step(new Grid(xs, n(0))));
      refused("Grid: sum" + at, () -> CheckedFields.sum(new Grid(xs, n(0))));
      refused("Event.Add.codes" + at, () -> CheckedFields.weigh(new Event.Add(xs, ns())));
      refused("Event.Add.more" + at, () -> CheckedFields.next(new Event.Add(ns(), xs)));
      refused("Event.Rows" + at, () -> CheckedFields.weigh(new Event.Rows(of(ns(), xs))));
      refused("Event.Grid" + at, () -> CheckedFields.weigh(new Event.Grid(new Grid(xs, n(0)))));
      refused("an array of Event" + at, () -> CheckedFields.weighAll(of(new Event.None(), new Event.Add(xs, ns()))));
      refused("Board.grids" + at, () -> CheckedFields.score(new Board(of(new Grid(xs, n(0))), null, new Rt.Pair<>(n(0), ns()), null)));
      refused("Board.best" + at, () -> CheckedFields.score(new Board(of(), xs, new Rt.Pair<>(n(0), ns()), null)));
      refused("Board.pair" + at, () -> CheckedFields.score(new Board(of(), null, new Rt.Pair<>(n(0), xs), null)));
      refused("Board.last" + at, () -> CheckedFields.score(new Board(of(), null, new Rt.Pair<>(n(0), ns()), new Grid(xs, n(0)))));
      refused("Box.many" + at, () -> CheckedFields.count(new Box<>(n(1), xs)));
      refused("Box.value" + at, () -> CheckedFields.count(new Box<>(bad, ns())));
      refused("Crate.Full" + at, () -> CheckedFields.weighCrate(new Crate.Full<>(xs, "")));
      refused("Crate.Lists" + at, () -> CheckedFields.weighCrate(new Crate.Lists<>(xs)));
      refused("Tray" + at, () -> CheckedFields.turn(new Tray<>(xs, n(0))));
      refused("Rope" + at, () -> CheckedFields.weight(new Rope.Leaf(xs)));
    }
    refused("Order.notes", () -> new Order(ns(), of("a", null)));
    refused("Box of strings", () -> CheckedFields.letters(new Box<>("a", of("a", null))));
  }
}
