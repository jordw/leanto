// Type classes (Examples/Classes.lean; port of tests/ts/classes.test.ts):
// dictionaries for user instances and generic functions, native code for
// builtin instances.
import static org.junit.jupiter.api.Assertions.assertEquals;

import examples.Classes;
import init.Prelude;
import init.data.ord.Basic;
import java.util.List;
import leanto.rt.Pair;
import org.junit.jupiter.api.Test;

class ClassesTest {
  static Classes.Money m(long c) {
    return new Classes.Money(T.n(c));
  }

  @Test
  void derivedBEqOnAStructure() {
    assertEquals(true, Classes.sameAmount(m(5), m(5)));
    assertEquals(false, Classes.sameAmount(m(5), m(6)));
  }

  @Test
  void genericFunctionWithABEqDictionary() {
    assertEquals(T.n(2), Classes.countMoney(m(1), List.of(m(1), m(2), m(1))));
    assertEquals(T.n(2), Classes.countNat(T.n(3), T.ns(3, 3, 4)));
    // callers from Java pass the dictionary themselves
    assertEquals(T.n(2), Classes.countEq(new Prelude.BEq<String>((a, b) -> a.equals(b)), "x", List.of("x", "y", "x")));
  }

  @Test
  void builtinInstancesMapToNativeCode() {
    assertEquals(T.n(6), Classes.total(T.ns(1, 2, 3)));
    assertEquals(T.n(0), Classes.total(List.of()));
    assertEquals(new Pair<>(T.n(6), T.ns(0, 2, 4)), Classes.totals(T.ns(1, 2)));
    assertEquals(true, Classes.hasSku(List.of("a", "b"), "b"));
    assertEquals(false, Classes.hasSku(List.of("a", "b"), "c"));
    assertEquals(T.n(7), Classes.larger(T.n(3), T.n(7)));
    assertEquals(List.of(Basic.Ordering.lt, Basic.Ordering.eq, Basic.Ordering.gt),
        List.of(Classes.order(T.n(1), T.n(2)), Classes.order(T.n(2), T.n(2)), Classes.order(T.n(3), T.n(2))));
  }
}
