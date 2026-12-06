// Fixtures.Nat53Keys: maps and sets keyed by Nat53 and Int53 (the ids,
// counts and times docs/guide.md recommends them for). summary(s, k) for
// every case of tests/vectors/nat53keys.json (Lean's results,
// tests/vectors/Nat53Keys.lean) must equal Lean's.
import static org.junit.jupiter.api.Assertions.assertEquals;

import fixtures.Nat53Keys;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import org.junit.jupiter.api.Test;

class Nat53KeysTest {
  @Test
  @SuppressWarnings("unchecked")
  void mapsKeyedByNat53AgreeWithLean() throws IOException {
    var v = (Map<String, Object>) Json.parse(Files.readString(Path.of("tests/vectors/nat53keys.json")));
    for (var c : (List<Map<String, Object>>) v.get("cases")) {
      String s = (String) c.get("s");
      String k = (String) c.get("k");
      assertEquals(c.get("result"), Nat53Keys.summary(s, Long.parseLong(k)), s + " " + k);
    }
  }
}
