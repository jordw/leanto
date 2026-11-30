// Fixtures/Cases.lean, replayed by name (port of tests/ts/cases.test.ts):
// `run(which, arg)` must give Lean's result for every case in
// tests/vectors/cases.json.
import static org.junit.jupiter.api.Assertions.assertEquals;

import fixtures.Cases;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import org.junit.jupiter.api.Test;

class CasesTest {
  @Test
  @SuppressWarnings("unchecked")
  void namedCasesReproduceLean() throws IOException {
    List<Map<String, Object>> cases =
        (List<Map<String, Object>>) Json.parse(Files.readString(Path.of("tests/vectors/cases.json")));
    for (Map<String, Object> c : cases) {
      String which = (String) c.get("which"), arg = (String) c.get("arg");
      assertEquals(c.get("result"), Cases.run(which, arg), which + "(" + arg + ")");
    }
  }
}
