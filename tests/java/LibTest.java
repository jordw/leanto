// Library coverage (Fixtures/Lib.lean; port of tests/ts/lib.test.ts): native
// mappings and library functions translated from their Lean definitions.
import static org.junit.jupiter.api.Assertions.assertEquals;

import fixtures.Lib;
import fixtures.Spike;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;
import java.util.Optional;
import leanto.rt.Pair;
import org.junit.jupiter.api.Test;

class LibTest {
  static final List<Lib.Order> ORDERS = List.of(
      new Lib.Order("a", T.n(100), true), new Lib.Order("b", T.n(250), false),
      new Lib.Order("c", T.n(40), false));

  @Test
  void filterFoldAllIsEmpty() {
    assertEquals(T.n(290), Lib.unpaidTotal(ORDERS));
    assertEquals(false, Lib.allPaid(ORDERS));
    assertEquals(false, Lib.allPaid(List.of()));
    assertEquals(true, Lib.allPaid(List.of(ORDERS.get(0))));
  }

  @Test
  void findHeadOptionMapGetD() {
    assertEquals(T.n(250), Lib.centsOf(ORDERS, "b"));
    assertEquals(T.n(0), Lib.centsOf(ORDERS, "zz"));
    assertEquals("a", Lib.firstId(ORDERS));
    assertEquals("none", Lib.firstId(List.of()));
  }

  @Test
  void getLastOptionBindZipWithPartitionToString() {
    assertEquals(Optional.empty(), Lib.lastCents(ORDERS));
    assertEquals(Optional.of(T.n(100)), Lib.lastCents(List.of(ORDERS.get(0))));
    assertEquals(Optional.empty(), Lib.lastCents(List.of()));
    assertEquals(T.ns(11, 22), Lib.pairSums(T.ns(1, 2, 3), T.ns(10, 20)));
    assertEquals(new Pair<>(List.of(ORDERS.get(0)), List.of(ORDERS.get(1), ORDERS.get(2))), Lib.split(ORDERS));
    assertEquals("#42", Lib.label(T.n(42)));
  }

  @Test
  void cursorOffsetsATailOfATail() {
    assertEquals(T.n(14), Spike.pairProducts(T.ns(1, 2, 3, 4, 5), T.n(0)));
    assertEquals(T.n(9), Spike.lastOr(T.n(9), List.of()));
    assertEquals(T.n(3), Spike.lastOr(T.n(9), T.ns(1, 2, 3)));
    List<BigInteger> big = new ArrayList<>();
    for (int i = 0; i < 1_000_000; i++) big.add(BigInteger.valueOf(i));
    assertEquals(T.n(999_999), Spike.lastOr(T.n(0), List.copyOf(big)));
  }

  @Test
  void partialApplicationAndFunctionsReturningFunctions() {
    assertEquals(T.ns(2, 4), Lib.doubled(T.ns(1, 2)));
    assertEquals(T.ns(2, 3), Lib.addOneTo(T.ns(1, 2)));
    assertEquals(T.n(3), Lib.three());
  }
}
