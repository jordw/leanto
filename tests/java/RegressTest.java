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

  @Test
  void hugeNatExponentsShiftsIndicesAndCodePoints() {
    BigInteger big = T.pow2(64);
    assertEquals(T.ns(1, 0, 1024, 1), List.of(Regress.powE(T.n(1), big), Regress.powE(T.n(0), big), Regress.powE(T.n(2), T.n(10)),
        Regress.powE(T.n(0), T.n(0))));
    assertEquals(T.ns(0, 48, 0, 0, 64), List.of(Regress.shlE(T.n(0), big), Regress.shlE(T.n(3), T.n(4)), Regress.shrE(T.n(5), big),
        Regress.shrE(T.n(5), T.pow2(31)), Regress.shrE(T.pow2(70), T.n(64))));
    assertEquals(T.ns(1, 0, 0, 0), List.of(Regress.litPow(T.n(1)), Regress.litPow(T.n(0)), Regress.litShl(T.n(0)),
        Regress.litShr(T.pow2(40))));
    assertEquals(T.ns(0, 65, 0, 0x10FFFF, 0), List.of(Regress.charE(T.pow2(32).add(T.n(65))), Regress.charE(T.n(65)),
        Regress.charE(T.n(0xD800)), Regress.charE(T.n(0x10FFFF)), Regress.charE(big.add(T.n(0x41)))));
    for (BigInteger i : List.of(big, T.pow2(32).add(T.n(1)))) {
      assertEquals(T.n(7), Regress.listGetD(T.ns(1, 2, 3), i));
      assertEquals(List.of(T.ns(1, 2, 3), T.ns(1, 2, 3), T.ns(1, 2, 3), T.ns()), List.of(Regress.listSet(T.ns(1, 2, 3), i),
          Regress.listErase(T.ns(1, 2, 3), i), Regress.listTake(T.ns(1, 2, 3), i), Regress.listDrop(T.ns(1, 2, 3), i)));
      assertEquals(T.n(7), Regress.arrGetD(T.ns(1, 2, 3), i));
      assertEquals(List.of(T.ns(1, 2, 3), T.ns(1, 2, 3), T.ns(1, 2, 3)), List.of(Regress.arrSet(T.ns(1, 2, 3), i),
          Regress.arrTake(T.ns(1, 2, 3), i), Regress.arrModify(T.ns(1, 2, 3), i)));
    }
    assertEquals(T.n(2), Regress.listGetD(T.ns(1, 2, 3), T.n(1)));
    assertEquals(List.of(T.ns(1, 9, 3), T.ns(1, 3), T.ns(1), T.ns(2, 3), T.ns(1, 3, 3)), List.of(Regress.listSet(T.ns(1, 2, 3), T.n(1)),
        Regress.listErase(T.ns(1, 2, 3), T.n(1)), Regress.listTake(T.ns(1, 2, 3), T.n(1)), Regress.listDrop(T.ns(1, 2, 3), T.n(1)),
        Regress.arrModify(T.ns(1, 2, 3), T.n(1))));
    BigInteger u = new BigInteger("18446744078004584707");
    assertEquals(List.of(3L, 259L, 65795L, 4295033091L), List.of(Regress.u8E(u), Regress.u16E(u), Regress.u32E(u), Regress.u64E(u)));
  }

  @Test
  void functionOfSevenArguments() {
    assertEquals(T.n(49), Regress.sum7(T.n(2)));
  }

  @Test
  void builtinConstructorsAsFunctions() {
    assertEquals(List.of(T.ns(0), T.ns(0, 1)), Regress.consAll(List.of(T.ns(), T.ns(1))));
    assertEquals(List.of(new leanto.rt.Pair<>(T.n(1), T.n(2)), new leanto.rt.Pair<>(T.n(1), T.n(3))), Regress.pairAll(T.ns(2, 3)));
    assertEquals(T.ns(1, 5), Regress.succAll(T.ns(0, 4)));
  }

  /** The lines `f` prints on `System.err`. */
  static List<String> stderrOf(Runnable f) {
    java.io.ByteArrayOutputStream buf = new java.io.ByteArrayOutputStream();
    java.io.PrintStream orig = System.err;
    System.setErr(new java.io.PrintStream(buf, true, java.nio.charset.StandardCharsets.UTF_8));
    try {
      f.run();
    } finally {
      System.setErr(orig);
    }
    String s = buf.toString(java.nio.charset.StandardCharsets.UTF_8);
    return s.isEmpty() ? List.of() : List.of(s.split("\\R"));
  }

  @Test
  void bangAccessorsPrintLeansPanicMessage() {
    List<Object> got = new java.util.ArrayList<>();
    assertEquals(List.of("PANIC at List.get!Internal Init.GetElem:333:18: invalid index", "Error: index out of bounds", "PANIC at Array.eraseIdx! Init.Data.Array.Basic:1874:47: invalid index", "Error: index out of bounds"), stderrOf(() -> {
      got.add(Regress.bangList(T.ns(1, 2), T.n(5)));
      got.add(Regress.bangArr(T.ns(1, 2), T.n(5)));
      got.add(Regress.eraseBang(T.ns(1, 2), T.n(5)));
      got.add(Regress.setBang(T.ns(1, 2), T.n(5)));
    }));
    assertEquals(List.of(T.n(0), T.n(0), T.ns(), T.ns(1, 2)), got);
    got.clear();
    assertEquals(List.of(), stderrOf(() -> {
      got.add(Regress.bangList(T.ns(1, 2), T.n(1)));
      got.add(Regress.bangArr(T.ns(1, 2), T.n(0)));
      got.add(Regress.eraseBang(T.ns(1, 2), T.n(0)));
      got.add(Regress.setBang(T.ns(1, 2), T.n(1)));
    }));
    assertEquals(List.of(T.n(2), T.n(1), T.ns(2), T.ns(1, 9)), got);
  }

  @Test
  void typesAndConstructorsWhoseNamesCollide() {
    assertEquals(T.n(36), Regress.collideAll(T.n(2)));
  }

  @Test
  void andInsideALambdaArgumentAppendInADoBlock() {
    var a1 = new leanto.rt.Pair<>("a", T.n(1));
    assertEquals(List.of(false, true), List.of(Regress.liveTag(List.of(a1, new leanto.rt.Pair<>("b", T.n(2))), List.of(a1), "a"),
        Regress.liveTag(List.of(a1, new leanto.rt.Pair<>("a", T.n(2))), List.of(a1), "a")));
    assertEquals(T.ns(1, 2, 3), Regress.appendLoop(List.of(T.ns(1), T.ns(), T.ns(2, 3))));
  }
}
