// Fixtures.Batch14 (v0.4 plan item 14: HashMap.alter/modify, lambdas in an
// array literal and returning lambdas, recursion through Option.map, fun (k, _),
// subscripted locals, a field named out, a constructor named like its type):
// summary(s, k) for every case of tests/vectors/batch14.json (Lean's results,
// tests/vectors/Batch14.lean) must equal Lean's.
import static org.junit.jupiter.api.Assertions.assertEquals;

import fixtures.Batch14;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import org.junit.jupiter.api.Test;

class Batch14Test {
  @Test
  @SuppressWarnings("unchecked")
  void batch14AgreesWithLean() throws IOException {
    var v = (Map<String, Object>) Json.parse(Files.readString(Path.of("tests/vectors/batch14.json")));
    var cases = (List<Map<String, Object>>) v.get("cases");
    for (var c : cases) {
      String s = (String) c.get("s");
      String k = (String) c.get("k");
      assertEquals(c.get("result"), Batch14.summary(s, new BigInteger(k)), s + " " + k);
    }
  }
}
