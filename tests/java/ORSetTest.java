// Observed-remove set (Examples/ORSet.lean; port of tests/ts/orset.test.ts):
// replicas, their operations and merges are generated from Lean. Every run
// must end with the replica states Lean computed (tests/vectors/orset.json,
// from tests/vectors/ORSet.lean).
import static org.junit.jupiter.api.Assertions.assertEquals;

import examples.ORSet;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.junit.jupiter.api.Test;

class ORSetTest {
  static final List<String> ELEMS = List.of("a", "b", "c", "d", "", "é", "𝄞");

  @SuppressWarnings("unchecked")
  static List<Map<String, Object>> runs() throws IOException {
    return (List<Map<String, Object>>) Json.parse(Files.readString(Path.of("tests/vectors/orset.json")));
  }

  static BigInteger big(Object s) {
    return new BigInteger((String) s);
  }

  static ORSet.Op op(Map<String, Object> o) {
    return switch ((String) o.get("op")) {
      case "add" -> new ORSet.Op.Add(big(o.get("replica")), (String) o.get("elem"));
      case "remove" -> new ORSet.Op.Remove(big(o.get("replica")), (String) o.get("elem"));
      default -> new ORSet.Op.Merge(big(o.get("dst")), big(o.get("src")));
    };
  }

  static Map<String, Object> replica(List<?> elements, Object clock, Object adds, Object removed) {
    Map<String, Object> out = new LinkedHashMap<>();
    out.put("elements", elements.stream().map(String.class::cast).sorted().toList());
    out.put("clock", String.valueOf(clock));
    out.put("adds", String.valueOf(adds));
    out.put("removed", String.valueOf(removed));
    return out;
  }

  @Test
  @SuppressWarnings("unchecked")
  void generatedORSetReproducesEveryLeanRun() throws IOException {
    List<Map<String, Object>> runs = runs();
    assertEquals(120, runs.size());
    for (int k = 0; k < runs.size(); k++) {
      Map<String, Object> r = runs.get(k);
      List<ORSet.Op> ops = ((List<Map<String, Object>>) r.get("ops")).stream().map(ORSetTest::op).toList();
      List<ORSet.Replica> rs = ORSet.run(big(r.get("n")), ops);
      List<Map<String, Object>> expected = ((List<Map<String, Object>>) r.get("replicas")).stream()
          .map(x -> replica((List<?>) x.get("elements"), x.get("clock"), x.get("adds"), x.get("removed"))).toList();
      List<Map<String, Object>> actual = rs.stream()
          .map(x -> replica(List.copyOf(ORSet.State_elements(x.state()).keySet()), x.clock(),
              x.state().adds().size(), x.state().removed().size())).toList();
      assertEquals(expected, actual, "run " + k);
      for (int i = 0; i < rs.size(); i++) {
        List<?> want = (List<?>) ((List<Map<String, Object>>) r.get("replicas")).get(i).get("elements");
        for (String e : ELEMS) {
          assertEquals(want.contains(e), ORSet.State_contains(rs.get(i).state(), e), "run " + k + " replica " + i + " " + e);
        }
      }
    }
  }
}
