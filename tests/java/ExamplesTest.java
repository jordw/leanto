// Behaviour of the generated Java for Examples/ (port of tests/ts/examples.test.ts,
// same expected values: Lean's semantics).
import static org.junit.jupiter.api.Assertions.assertEquals;

import examples.Billing;
import fixtures.Spike;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;
import java.util.function.Function;
import leanto.rt.Pair;
import org.junit.jupiter.api.Test;

class ExamplesTest {
  @Test
  void subtotalSumsUnitPriceTimesQuantity() {
    List<Billing.LineItem> items = List.of(
        new Billing.LineItem("a", T.n(250), T.n(2)), new Billing.LineItem("b", T.n(99), T.n(3)));
    assertEquals(T.n(797), Billing.subtotal(items));
    assertEquals(T.n(0), Billing.subtotal(List.of()));
    // no float rounding: values beyond 2^53
    assertEquals(T.pow2(60).multiply(T.n(3)),
        Billing.subtotal(List.of(new Billing.LineItem("x", T.pow2(60), T.n(3)))));
  }

  @Test
  void tierPctMatchesEachEnumConstructor() {
    assertEquals(T.ns(0, 5, 15), List.of(Billing.tierPct(Billing.Tier.basic),
        Billing.tierPct(Billing.Tier.silver), Billing.tierPct(Billing.Tier.gold)));
  }

  @Test
  void natSubtractionTruncatesAtZero() {
    assertEquals(T.n(0), Spike.PosNat_pred(new Spike.PosNat(T.n(1))));
    // stdOps: s.length + (n - 3) + xs.length, a.push n
    assertEquals(new Pair<>(T.n(3), T.ns(1, 1)), Spike.stdOps("ab", T.n(1), T.ns(7), T.ns(1)));
  }

  @Test
  void stringLengthCountsCodePoints() {
    assertEquals(new Pair<>(T.n(2), T.ns(3)), Spike.stdOps("👍é", T.n(3), List.of(), List.of()));
  }

  @Test
  void taggedUnions() {
    assertEquals(T.n(12), Spike.area(new Spike.Shape.Circle(T.n(2))));
    assertEquals(T.n(12), Spike.area(new Spike.Shape.Rect(T.n(3), T.n(4))));
    assertEquals(T.n(0), Spike.area(new Spike.Shape.Empty()));
  }

  @Test
  void polymorphicFunctionsAndStructures() {
    assertEquals("d", Spike.firstOr(List.<String>of(), "d"));
    assertEquals("x", Spike.firstOr(List.of("x", "y"), "d"));
    assertEquals(new Spike.Pair<>(T.n(2), T.n(1)), Spike.swap(new Spike.Pair<>(T.n(1), T.n(2))));
    assertEquals("only", Spike.safeHead(List.of("only")));
  }

  @Test
  void selfTailRecursionOverAListRunsAsALoopInLinearTime() {
    // 10^6 elements: a loop that copied the tail each step would never finish
    List<BigInteger> xs = new ArrayList<>();
    for (int i = 0; i < 1_000_000; i++) xs.add(BigInteger.valueOf(i));
    assertEquals(T.n(999_999L * 1_000_000L / 2), Spike.sumAcc(List.copyOf(xs), T.n(0)));
    assertEquals(T.ns(30, 4), Spike.dropSmall(T.ns(1, 2, 30, 4)));
    assertEquals(List.of(), Spike.dropSmall(T.ns(1, 2)));
  }

  @Test
  void aLambdaCapturingAParameterSeesTheValueOfItsOwnIteration() {
    // adders [1, 2] 10 [] = [fun y => y + 2 + 11, fun y => y + 1 + 10]
    List<Function<BigInteger, BigInteger>> fs = Spike.adders(T.ns(1, 2), T.n(10), List.of());
    assertEquals(T.ns(13, 11), fs.stream().map(f -> f.apply(T.n(0))).toList());
  }

  @Test
  void joinPointsAndUserCalls() {
    assertEquals("big!", Spike.classify(T.n(11), "!"));
    assertEquals("small!", Spike.classify(T.n(10), "!"));
    // z = x + 1 = 3; z*z + z*x + y*z + x*y*z = 9 + 6 + 15 + 30
    assertEquals(T.n(60), Spike.joinPt(true, T.n(2), T.n(5)));
    assertEquals(T.n(12), Spike.quad(T.n(3)));
  }
}
