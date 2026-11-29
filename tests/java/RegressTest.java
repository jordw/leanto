// Regressions found by the VERINA corpus (Fixtures/Regress.lean,
// corpus/REPORT.md; port of tests/ts/regress.test.ts). Expected values are
// Lean's own (`#eval`).
import static org.junit.jupiter.api.Assertions.assertEquals;

import fixtures.Regress;
import java.math.BigInteger;
import java.util.List;
import java.util.Optional;
import org.junit.jupiter.api.Test;

class RegressTest {
  static Regress.Pt pt(long x, long y) {
    return new Regress.Pt(T.n(x), T.n(y));
  }

  @Test
  void decidableIsABool() {
    assertEquals(List.of(true, true, false, false),
        List.of(Regress.isOdd(T.n(3)), Regress.isOdd(T.n(-3)), Regress.isOdd(T.n(4)), Regress.isOdd(T.n(0))));
    assertEquals(List.of(false, true, true),
        List.of(Regress.notBelow(T.n(1), T.n(2)), Regress.notBelow(T.n(2), T.n(2)), Regress.notBelow(T.n(3), T.n(2))));
    assertEquals(List.of(true, false), List.of(Regress.differ("a", "b"), Regress.differ("a", "a")));
    assertEquals(List.of(true, true, false, true, false, false),
        T.ns(16, 8, 6, 1, 0, -4).stream().map(Regress::isPow2).toList());
    assertEquals(Optional.of(T.n(2)), Regress.firstOdd(T.ns(2, 4, -3, 5)));
    assertEquals(Optional.empty(), Regress.firstOdd(T.ns(2, 4)));
    assertEquals(Optional.empty(), Regress.firstOdd(T.ns()));
  }

  @Test
  void eqOnLists() {
    assertEquals(List.of(true, false, true, false, false),
        List.of(Regress.sameList(T.ns(1, 2), T.ns(1, 2)), Regress.sameList(T.ns(1, 2), T.ns(1, 3)),
            Regress.sameList(T.ns(), T.ns()), Regress.sameList(T.ns(1), T.ns()),
            Regress.sameList(T.ns(1, 2), T.ns(1))));
    assertEquals(List.of(true, false, false),
        List.of(Regress.samePts(List.of(pt(1, -1), pt(2, 2)), List.of(pt(1, -1), pt(2, 2))),
            Regress.samePts(List.of(pt(1, -1)), List.of(pt(1, 1))),
            Regress.samePts(List.of(), List.of(pt(0, 0)))));
    assertEquals(List.of(true, false, true),
        List.of(Regress.sameNested(List.of(T.ns(1), T.ns(2, 3)), List.of(T.ns(1), T.ns(2, 3))),
            Regress.sameNested(List.of(T.ns(1), T.ns(2, 3)), List.of(T.ns(1), T.ns(2))),
            Regress.sameNested(List.of(T.ns()), List.of(T.ns()))));
    List<BigInteger> main = T.ns(3, 1, 2, 4);
    assertEquals(List.of(true, false, true, true, false, true, false),
        List.of(Regress.isSublist(T.ns(1, 2), main), Regress.isSublist(T.ns(2, 3), main),
            Regress.isSublist(T.ns(3, 1), main), Regress.isSublist(T.ns(4), main),
            Regress.isSublist(T.ns(5), main), Regress.isSublist(T.ns(), T.ns()),
            Regress.isSublist(T.ns(1, 2, 3), T.ns(1, 2))));
  }

  @Test
  void namesThatDifferOnlyInCase() {
    assertEquals(T.n(2), Regress.CountBelow(T.ns(1, 2, 3, 4, 5), T.n(3)));
    assertEquals(T.n(0), Regress.CountBelow(T.ns(), T.n(10)));
    assertEquals(T.n(1), Regress.countBelow(T.ns(-1, 0, 1), T.n(0)));
    assertEquals(T.ns(4, 5, 0, 1, 3, 9), T.ns(16, 26, 0, 1, 15, 99).stream().map(Regress::SquareRoot).toList());
    assertEquals(T.n(12), Regress.caseParams(T.n(1), T.n(2)));
  }

  @Test
  void getBangOnArraysOfArrays() {
    List<List<BigInteger>> a = List.of(T.ns(1, 2), T.ns(3, 4));
    assertEquals(List.of(T.ns(1, 2), T.ns(9, 4)), Regress.setCell(a, T.n(1), T.n(0), T.n(9)));
    assertEquals(a, Regress.setCell(a, T.n(5), T.n(0), T.n(9)));
    assertEquals(T.ns(4, 0, 0),
        List.of(Regress.cell(a, T.n(1), T.n(1)), Regress.cell(a, T.n(2), T.n(0)), Regress.cell(a, T.n(0), T.n(7))));
    List<List<BigInteger>> r = List.of(T.ns(1, -2), T.ns(3));
    assertEquals(List.of(T.ns(1, -2), T.ns(3), T.ns()),
        List.of(Regress.row(r, T.n(0)), Regress.row(r, T.n(1)), Regress.row(r, T.n(2))));
  }

  /** Found by a code review; the values are checked by `#guard` in Fixtures/Regress.lean. */
  @Test
  void reviewFindings() {
    assertEquals(T.ns(5, -2, 6), List.of(Regress.negNeg(T.n(5)), Regress.negNeg(T.n(-2)), Regress.negNegLit(T.n(2))));
    assertEquals(T.ns(1, 5, 0, 8), T.ns(0, 4, -1, -5).stream().map(Regress::payload).toList());
    assertEquals(new Regress.Narrow(T.n(1), T.n(2)), Regress.narrow(new Regress.Wide(T.n(1), T.n(2), T.n(3))));
    assertEquals(new Regress.Wide(T.n(2), T.n(2), T.n(3)), Regress.bumpA(new Regress.Wide(T.n(1), T.n(2), T.n(3))));
    assertEquals(List.of("x1", "?"), List.of(Regress.labelOf(Regress.mkItem("x")), Regress.labelOf(new Regress.Labeled.Blank())));
    assertEquals(T.ns(4, 6, 406, 12), List.of(Regress.foo_(T.n(3)), Regress.foo_2(T.n(3)), Regress.fooBoth(T.n(3)), Regress.doubles(T.n(1), T.n(2))));
  }

  @Test
  void utf8BytesAndUIntWidthConversions() {
    assertEquals(T.ns(1676, 10, 0), List.of(Regress.utf8Sum("aé€𝄞"), Regress.utf8Size("aé€𝄞"), Regress.utf8Size("")));
    assertEquals(new leanto.rt.Pair<>(1L, 0x2_FFFF_FD03L), Regress.widths(0xFFFF_FF01L));
    assertEquals(15427L, Regress.foldU16(List.of(200L, 255L, 1L)));
  }

  @Test
  void review20261129() {
    // keys with a derived BEq; host-order lists as a haystack
    assertEquals(T.ns(6, 0, 6), List.of(Regress.swatches(T.ns(0, 1, 2, 3, 4, 5, 6, 7)), Regress.swatches(List.of()),
        Regress.decKeys(T.ns(0, 1, 2, 3, 4, 5, 6))));
    assertEquals(List.of(true, false, true, false), List.of(Regress.doubledHas(T.ns(1, 2, 3), T.n(4)),
        Regress.doubledHas(T.ns(1, 2, 3), T.n(3)), Regress.bigElem(T.ns(1, 5), T.n(5)), Regress.bigElem(T.ns(1, 5), T.n(1))));
  }

  @Test
  void moduleUnderAModuleWithItsOwnFile() {
    assertEquals("p406", fixtures.regress.Child.viaParent(T.n(3)));
  }
}
