// Fixtures.ArrayFind (Array.find?, findSome?, findRev?, findSomeRev?, once
// rejected as "types as values"): summary(s, k) for every case of
// tests/vectors/arrayfind.json, computed by Lean with the library functions
// (tests/vectors/ArrayFind.lean), must equal Lean's result.
import static org.junit.jupiter.api.Assertions.assertEquals;

import fixtures.ArrayFind;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import org.junit.jupiter.api.Test;

class ArrayFindTest {
  @Test
  @SuppressWarnings("unchecked")
  void arraySearchesAgreeWithLean() throws IOException {
    var cases = (List<Map<String, Object>>) Json.parse(Files.readString(Path.of("tests/vectors/arrayfind.json")));
    for (var c : cases) {
      String s = (String) c.get("s");
      String k = (String) c.get("k");
      assertEquals(c.get("result"), ArrayFind.summary(s, new BigInteger(k)), s + " " + k);
    }
  }
}
