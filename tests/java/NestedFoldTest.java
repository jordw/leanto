// Fixtures.NestedFold: lists built by `::` in folds and loops nested in one
// another (Leanto/InPlace.lean). checkAt(w, n) for every case of
// tests/vectors/nestedfold.json (Lean's results,
// tests/vectors/NestedFold.lean) must equal Lean's.
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;

import fixtures.NestedFold;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import org.junit.jupiter.api.Test;

class NestedFoldTest {
  @Test
  @SuppressWarnings("unchecked")
  void nestedFoldsAgreeWithLean() throws IOException {
    var v = (Map<String, Object>) Json.parse(Files.readString(Path.of("tests/vectors/nestedfold.json")));
    var cases = (List<Map<String, Object>>) v.get("cases");
    assertFalse(cases.isEmpty());
    for (var c : cases) {
      String w = (String) c.get("w");
      String n = (String) c.get("n");
      assertEquals(c.get("result"), NestedFold.checkAt(w, Long.parseLong(n)), w + " " + n);
    }
  }
}
