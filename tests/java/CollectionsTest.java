// Std.HashMap and Array library functions (Fixtures/Collections.lean): the
// maps as host code sees them. Their results are checked in every language by
// Fixtures/Replay/Collections.lean (ReplayTest.java).
import static org.junit.jupiter.api.Assertions.assertEquals;

import fixtures.Collections;
import java.math.BigInteger;
import java.util.List;
import java.util.Map;
import leanto.rt.Pair;
import org.junit.jupiter.api.Test;

class CollectionsTest {
  @Test
  void hostLookupsCompareKeysByValueAndUpdatesNeverModifyTheirArgument() {
    // BigInteger keys compare by value
    assertEquals(T.n(1), Collections.tally(List.of("x")).get("x"));
    assertEquals(T.n(1), Collections.ofPairs(List.of(new Pair<>(T.n(5), T.n(1)))).get(new BigInteger("5")));
    Map<BigInteger, BigInteger> m = Collections.ofPairs(List.of(new Pair<>(T.n(1), T.n(1)), new Pair<>(T.n(2), T.n(2))));
    Collections.edit(m);
    assertEquals(2, m.size());
    assertEquals(T.n(1), m.get(T.n(1)));
  }
}
