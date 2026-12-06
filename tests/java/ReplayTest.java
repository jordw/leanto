// Replays every suite of Fixtures.Replay (Fixtures/Replay/*.lean): each case
// runs in the generated code and must give the string Lean gave
// (tests/vectors/replay.json, from tests/vectors/Replay.lean).
import static org.junit.jupiter.api.Assertions.assertEquals;

import fixtures.Replay;
import fixtures.replay.All;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.stream.Stream;
import leanto.rt.Unit;
import org.junit.jupiter.api.DynamicTest;
import org.junit.jupiter.api.TestFactory;

class ReplayTest {
  @TestFactory
  @SuppressWarnings("unchecked")
  Stream<DynamicTest> everyCaseGivesLeansResult() throws IOException {
    List<Map<String, Object>> rows =
        (List<Map<String, Object>>) Json.parse(Files.readString(Path.of("tests/vectors/replay.json")));
    List<Replay.Suite> suites = All.suites();
    List<Object> names = rows.stream().map(r -> r.get("suite")).distinct().toList();
    DynamicTest same = DynamicTest.dynamicTest("the suites are Lean's",
        () -> assertEquals(names, suites.stream().map(Replay.Suite::name).toList()));
    return Stream.concat(Stream.of(same), suites.stream().map(suite -> DynamicTest.dynamicTest(suite.name(), () -> {
      List<Map<String, Object>> want = rows.stream().filter(r -> suite.name().equals(r.get("suite"))).toList();
      List<String> failures = new ArrayList<>();
      int i = 0;
      for (Replay.Case c : suite.cases()) {
        String got;
        try {
          got = c.run().apply(Unit.UNIT);
        } catch (RuntimeException | StackOverflowError e) {
          got = "threw " + e;
        }
        Map<String, Object> w = i < want.size() ? want.get(i) : null;
        if (w == null || !c.name().equals(w.get("case")) || !got.equals(w.get("result"))) {
          failures.add(c.name() + ": got " + got + "; Lean: " + (w == null ? "no case" : w.get("case") + " = " + w.get("result")));
        }
        i++;
      }
      assertEquals(List.of(), failures);
      assertEquals(want.size(), suite.cases().size());
    })));
  }
}
