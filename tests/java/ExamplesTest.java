// What host code sees of the generated Java for Examples/ and
// Fixtures/Spike.lean. Results are Lean's, replayed in every language
// (Fixtures/Replay/Cart.lean, Fixtures/Replay/Spike.lean); this file checks
// only what a replayed case cannot.
import fixtures.Spike;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;
import org.junit.jupiter.api.Test;

class ExamplesTest {
  @Test
  void selfTailRecursionOverAHostBuiltListRunsAsALoop() {
    // 10^6 elements: a loop that copied the tail each step would never
    // finish, and recursion would overflow the stack
    List<BigInteger> xs = new ArrayList<>();
    for (int i = 0; i < 1_000_000; i++) xs.add(BigInteger.valueOf(i));
    List<BigInteger> list = List.copyOf(xs);
    Spike.sumAcc(list, T.n(0));
    Spike.lastOr(T.n(0), list);
  }
}
