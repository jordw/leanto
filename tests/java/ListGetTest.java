// Fixtures.ListGet (`xs[i]?` on a List, once an O(i)
// loop): summary(s, k) for every case of
// tests/vectors/listget.json, computed by Lean with the library functions
// (tests/vectors/ListGet.lean), must equal Lean's result.
import static org.junit.jupiter.api.Assertions.assertEquals;

import fixtures.ListGet;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import org.junit.jupiter.api.Test;

class ListGetTest {
  @Test
  @SuppressWarnings("unchecked")
  void listLookupsAgreeWithLean() throws IOException {
    var cases = (List<Map<String, Object>>) Json.parse(Files.readString(Path.of("tests/vectors/listget.json")));
    for (var c : cases) {
      String s = (String) c.get("s");
      String k = (String) c.get("k");
      assertEquals(c.get("result"), ListGet.summary(s, new BigInteger(k)), s + " " + k);
    }
  }
}
