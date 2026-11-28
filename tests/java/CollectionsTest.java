// Std.HashMap and Array library functions (Fixtures/Collections.lean; port of
// tests/ts/collections.test.ts). Expected values are Lean's own (`#eval`).
import static org.junit.jupiter.api.Assertions.assertEquals;

import fixtures.Collections;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import leanto.rt.Pair;
import org.junit.jupiter.api.Test;

class CollectionsTest {
  /** `ofPairs [(k, v), …]`. */
  static Map<BigInteger, BigInteger> of(long... kvs) {
    List<Pair<BigInteger, BigInteger>> ps = new ArrayList<>();
    for (int i = 0; i < kvs.length; i += 2) ps.add(new Pair<>(T.n(kvs[i]), T.n(kvs[i + 1])));
    return Collections.ofPairs(List.copyOf(ps));
  }

  static List<Pair<BigInteger, String>> kv(Object... xs) {
    List<Pair<BigInteger, String>> out = new ArrayList<>();
    for (int i = 0; i < xs.length; i += 2) out.add(new Pair<>(T.n((Integer) xs[i]), (String) xs[i + 1]));
    return List.copyOf(out);
  }

  @Test
  void hashMapInsertGetDGetOnANativeMap() {
    assertEquals(T.n(3), Collections.countOf(List.of("a", "b", "a", "c", "a"), "a"));
    assertEquals(T.n(0), Collections.countOf(List.of("a", "b"), "z"));
    assertEquals(Optional.of(T.n(11)), Collections.lookup(of(1, 10, 2, 20, 1, 11), T.n(1)));
    assertEquals(Optional.empty(), Collections.lookup(of(1, 10), T.n(3)));
    assertEquals(T.n(10), Collections.lookupOr(of(1, 10), T.n(1)));
    assertEquals(T.n(0), Collections.lookupOr(of(1, 10), T.n(2)));
    // BigInteger keys compare by value
    assertEquals(T.n(1), Collections.tally(List.of("x")).get("x"));
    assertEquals(T.n(1), of(5, 1).get(new BigInteger("5")));
  }

  @Test
  void hashMapEraseInsertIfNewModifyAlterSizeContainsIsEmpty() {
    Map<BigInteger, BigInteger> m = of(1, 1, 2, 2, 3, 3, 4, 4, 5, 5);
    assertEquals(new Pair<>(T.n(4), new Pair<>(false, T.n(107))), Collections.edit(m));
    assertEquals(new Pair<>(T.n(2), new Pair<>(false, T.n(90))), Collections.edit(of()));
    // updates never modify their argument
    assertEquals(5, m.size());
    assertEquals(T.n(1), m.get(T.n(1)));
  }

  @Test
  void arrayFunctionsWithStartStopRanges() {
    assertEquals(T.n(5), Collections.sumRange(T.ns(1, 2, 3, 4, 5), T.n(1), T.n(3)));
    assertEquals(T.n(12), Collections.sumRange(T.ns(1, 2, 3, 4, 5), T.n(2), T.n(99)));
    assertEquals(T.n(0), Collections.sumRange(T.ns(1, 2, 3), T.n(3), T.n(1)));
    assertEquals(T.n(6), Collections.sumAll(T.ns(1, 2, 3)));
    assertEquals(List.of(true, false), List.of(Collections.allPos(T.ns(0, 1, 2), T.n(1), T.n(3)),
        Collections.allPos(T.ns(0, 1, 2), T.n(0), T.n(3))));
    assertEquals(List.of(false, false, true), List.of(Collections.anyBig(T.ns(10, 1, 2), T.n(1), T.n(9)),
        Collections.anyBig(T.ns(1, 10), T.n(0), T.n(1)), Collections.anyBig(T.ns(1, 10), T.n(0), T.n(2))));
    assertEquals(T.ns(2, 4), Collections.evens(T.ns(1, 2, 3, 4, 6), T.n(1), T.n(4)));
    assertEquals(T.ns(2, 3), Collections.slice(T.ns(1, 2, 3, 4), T.n(1), T.n(3)));
    assertEquals(List.of(), Collections.slice(T.ns(1, 2, 3), T.n(2), T.n(1)));
    assertEquals(T.ns(2, 3), Collections.slice(T.ns(1, 2, 3), T.n(1), T.n(10)));
  }

  @Test
  void arrayModifyEraseIdxBangBackGetD() {
    assertEquals(T.ns(1, 3), Collections.bump(T.ns(1, 2), T.n(1)));
    assertEquals(T.ns(1, 2), Collections.bump(T.ns(1, 2), T.n(5)));
    assertEquals(T.ns(1, 3), Collections.dropAt(T.ns(1, 2, 3), T.n(1)));
    // out of range Lean panics and returns `default`
    assertEquals(List.of(), Collections.dropAt(T.ns(1, 2, 3), T.n(7)));
    assertEquals(Optional.of(T.n(3)), Collections.lastOf(T.ns(1, 2, 3)));
    assertEquals(Optional.empty(), Collections.lastOf(List.of()));
    assertEquals(T.ns(1, 99), List.of(Collections.getOr(T.ns(1), T.n(0)), Collections.getOr(T.ns(1), T.n(4))));
  }

  @Test
  void listMergeSortStableAndLeansAlgorithmForOrdersThatAreNotTotal() {
    assertEquals(T.ns(9, 6, 5, 4, 3, 2, 1, 1), Collections.sortDesc(T.ns(3, 1, 4, 1, 5, 9, 2, 6)));
    assertEquals(kv(1, "b", 1, "d", 2, "a", 2, "c"), Collections.sortByKey(kv(2, "a", 1, "b", 2, "c", 1, "d")));
    assertEquals(kv(1, "d", 1, "b", 2, "e", 2, "c", 2, "a"),
        Collections.sortStrict(kv(2, "a", 1, "b", 2, "c", 1, "d", 2, "e")));
  }
}
