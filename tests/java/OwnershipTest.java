// Host code may keep the values it passes to generated functions: those are
// never updated in place (Leanto/Own.lean, "The boundary with host code";
// port of tests/ts/ownership.test.ts). The host's lists here are
// List.of(...), which cannot change: an update in place would throw.
import static org.junit.jupiter.api.Assertions.assertEquals;

import fixtures.Aliasing;
import java.util.ArrayList;
import java.util.List;
import org.junit.jupiter.api.Test;

class OwnershipTest {
  static Aliasing.Hold input() {
    return new Aliasing.Hold(T.ns(1), List.of("t"), T.n(0));
  }

  @Test
  void valuesTheHostPassesAreNotUpdatedInPlace() {
    Aliasing.Hold h = input();
    Aliasing.Hold a = Aliasing.holdRun(h, T.n(3));
    Aliasing.Hold b = Aliasing.holdRun(h, T.n(3));
    assertEquals(input(), h);
    assertEquals(b, a);
    Aliasing.Hold c = Aliasing.holdStep(a, T.n(9));
    assertEquals(b, a);
    assertEquals(c, Aliasing.holdStep(a, T.n(9)));
    assertEquals(Aliasing.holdStep(input(), T.n(9)), Aliasing.holdStep(h, T.n(9)));
    assertEquals(input(), h);
  }

  @Test
  void modifiableHostListsAreNotUpdatedEither() {
    Aliasing.Hold h = new Aliasing.Hold(new ArrayList<>(T.ns(1)), new ArrayList<>(List.of("t")), T.n(0));
    Aliasing.Hold a = Aliasing.holdRun(h, T.n(3));
    assertEquals(input(), h);
    assertEquals(a, Aliasing.holdRun(input(), T.n(3)));
  }
}
