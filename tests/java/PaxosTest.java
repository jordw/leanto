// Single-decree Paxos (Examples/Paxos.lean; port of tests/ts/paxos.test.ts):
// the protocol and its simulated cluster are generated from Lean. Every run
// must match Lean's own run of the same seed exactly (tests/vectors/paxos.json,
// from tests/vectors/Paxos.lean).
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import examples.Paxos;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.junit.jupiter.api.Test;

class PaxosTest {
  @SuppressWarnings("unchecked")
  static List<Map<String, Object>> runs() throws IOException {
    return (List<Map<String, Object>>) Json.parse(Files.readString(Path.of("tests/vectors/paxos.json")));
  }

  static BigInteger big(Object s) {
    return new BigInteger((String) s);
  }

  @Test
  void generatedPaxosReproducesEveryLeanRunExactly() throws IOException {
    List<Map<String, Object>> runs = runs();
    assertEquals(240, runs.size());
    for (Map<String, Object> r : runs) {
      Paxos.Config cfg = new Paxos.Config(big(r.get("size")), big(r.get("dropPct")), big(r.get("timeoutPct")));
      Paxos.Cluster c = Paxos.simulate(cfg, Long.parseUnsignedLong((String) r.get("seed")), big(r.get("steps")));
      Map<String, Object> actual = new LinkedHashMap<>();
      actual.put("chosen", Paxos.Cluster_chosen(c).stream().map(o -> o.orElse(null)).toList());
      actual.put("agrees", Paxos.Cluster_agrees(c));
      actual.put("delivered", c.delivered().toString());
      actual.put("dropped", c.dropped().toString());
      actual.put("inflight", String.valueOf(c.inflight().size()));
      actual.put("finalSeed", Long.toUnsignedString(c.seed()));
      actual.put("ballots", c.nodes().stream().map(n -> n.ballot().round().toString()).toList());
      Map<String, Object> expected = new LinkedHashMap<>();
      for (String k : actual.keySet()) expected.put(k, r.get(k));
      assertEquals(expected, actual, "size " + r.get("size") + " seed " + r.get("seed") + " steps " + r.get("steps"));
    }
  }

  @Test
  void agreementHoldsOnManyMoreSeedsThanTheVectorsCover() {
    Paxos.Config cfg = new Paxos.Config(T.n(5), T.n(20), T.n(5));
    for (long seed = 0; seed < 500; seed++) {
      Paxos.Cluster c = Paxos.simulate(cfg, seed, T.n(600));
      final long s = seed;
      assertTrue(Paxos.Cluster_agrees(c), () -> "seed " + s + ": " + Paxos.Cluster_chosen(c));
    }
  }
}
