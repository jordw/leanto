// Raft (Examples/Raft.lean; port of tests/ts/raft.test.ts): the protocol and
// its simulated cluster are generated from Lean. Every run must match Lean's
// own run of the same seed exactly (tests/vectors/raft.json, from
// tests/vectors/Raft.lean).
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import examples.Raft;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.junit.jupiter.api.Test;

class RaftTest {
  static final List<String> INPUTS = List.of(
      "size", "timeoutPct", "heartbeatPct", "clientPct", "crashPct", "partitionPct", "dropPct", "dupPct", "seed", "steps");

  @SuppressWarnings("unchecked")
  static List<Map<String, Object>> runs() throws IOException {
    return (List<Map<String, Object>>) Json.parse(Files.readString(Path.of("tests/vectors/raft.json")));
  }

  static BigInteger big(Object s) {
    return new BigInteger((String) s);
  }

  static Raft.Config configOf(Map<String, Object> r) {
    return new Raft.Config(big(r.get("size")), big(r.get("timeoutPct")), big(r.get("heartbeatPct")),
        big(r.get("clientPct")), big(r.get("crashPct")), big(r.get("partitionPct")), big(r.get("dropPct")),
        big(r.get("dupPct")));
  }

  static Map<String, Object> summary(Raft.Cluster c) {
    Map<String, Object> s = new LinkedHashMap<>();
    s.put("leaders", Raft.Cluster_leaders(c).stream()
        .map(p -> List.of(p.fst().toString(), p.snd().toString())).toList());
    s.put("terms", c.nodes().stream().map(n -> n.currentTerm().toString()).toList());
    s.put("committed", c.nodes().stream()
        .map(n -> Raft.Node_committed(n).stream().map(e -> e.term() + ":" + e.cmd()).toList()).toList());
    s.put("logSizes", c.nodes().stream().map(n -> String.valueOf(n.log().size())).toList());
    s.put("delivered", c.delivered().toString());
    s.put("dropped", c.dropped().toString());
    s.put("duplicated", c.duplicated().toString());
    s.put("crashes", c.crashes().toString());
    s.put("partitions", c.partitions().toString());
    s.put("requests", c.requests().toString());
    s.put("inflight", String.valueOf(c.inflight().size()));
    s.put("finalSeed", Long.toUnsignedString(c.seed()));
    s.put("electionSafety", Raft.Cluster_electionSafety(c));
    s.put("logMatching", Raft.Cluster_logMatching(c));
    s.put("stateMachineSafety", Raft.Cluster_stateMachineSafety(c));
    s.put("leaderCompleteness", Raft.Cluster_leaderCompleteness(c));
    return s;
  }

  @Test
  void generatedRaftReproducesEveryLeanRunExactly() throws IOException {
    List<Map<String, Object>> runs = runs();
    assertEquals(180, runs.size());
    for (Map<String, Object> r : runs) {
      Raft.Cluster c = Raft.simulate(configOf(r), Long.parseUnsignedLong((String) r.get("seed")), big(r.get("steps")));
      Map<String, Object> expected = new LinkedHashMap<>(r);
      INPUTS.forEach(expected::remove);
      assertEquals(expected, summary(c), "size " + r.get("size") + " seed " + r.get("seed") + " steps " + r.get("steps"));
    }
  }

  @Test
  void runsElectLeadersCommitEntriesAndStaySafeOnMoreSeeds() {
    Raft.Config cfg = new Raft.Config(T.n(5), T.n(3), T.n(8), T.n(5), T.n(1), T.n(1), T.n(10), T.n(5));
    int committed = 0;
    for (long seed = 0; seed < 200; seed++) {
      Raft.Cluster c = Raft.simulate(cfg, seed, T.n(800));
      Map<String, Object> s = summary(c);
      assertTrue((Boolean) s.get("electionSafety") && (Boolean) s.get("logMatching")
          && (Boolean) s.get("stateMachineSafety") && (Boolean) s.get("leaderCompleteness"), "seed " + seed);
      assertFalse(((List<?>) s.get("leaders")).isEmpty(), "seed " + seed + ": no leader");
      if (!c.committed().isEmpty()) committed++;
    }
    assertTrue(committed >= 190, "only " + committed + " of 200 runs committed entries");
  }
}
