// Fixtures/Cases.lean, replayed by name (port of tests/ts/cases.test.ts):
// `run(which, arg)` must give Lean's result for every case in
// tests/vectors/cases.json, except the recursions deeper than the thread's
// stack, which throw `Rt.RecursionTooDeepException` naming the entry point
// `run` (docs/limitations.md, "Recursion depth").
// TOO_DEEP lists the cases that may: the recursions (other than
// self tail calls) 20,000 or more levels deep. Each of them gives Lean's result
// or that error; the deepest, 1,000,001 levels of mutual recursion, always
// raises it. No other case may raise it.
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import fixtures.Cases;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import leanto.rt.Rt;
import org.junit.jupiter.api.Test;

class CasesTest {
  static final List<String> TOO_DEEP =
      List.of(
          "deep.sumList(20000)",
          "deep.doubleAll(20000)",
          "deep.maxList(20000)",
          "deep.alternate(20000)",
          "deep.evens(20000)",
          "deep.addDigits(20000)",
          "deep.triangle(20000)",
          "deep.isort(20000)",
          "deep.joinWith(20000)",
          "rec.left(100000)",
          "rec.right(100000)",
          "rec.zigzag(100000)",
          "rec.sumTo(100000)",
          "rec.leftSum(100000)",
          "rec.cmds(100000)",
          "rec.evenSum(100000)",
          "rec.evenOdd(1000000)",
          "rec.evenOdd(1000001)",
          "trees.even(50000)",
          "trees.chain(100000)");

  @Test
  @SuppressWarnings("unchecked")
  void namedCasesReproduceLean() throws IOException {
    List<Map<String, Object>> cases =
        (List<Map<String, Object>>) Json.parse(Files.readString(Path.of("tests/vectors/cases.json")));
    List<String> deep = new ArrayList<>();
    for (Map<String, Object> c : cases) {
      String which = (String) c.get("which"), arg = (String) c.get("arg");
      String key = which + "(" + arg + ")";
      String got;
      try {
        got = Cases.run(which, arg);
      } catch (Rt.RecursionTooDeepException e) {
        assertEquals("run", e.fn(), key);
        assertTrue(
            e.getMessage().startsWith("leanto: recursion too deep in run (stack limit of Java"),
            e.getMessage());
        deep.add(key);
        continue;
      }
      assertEquals(c.get("result"), got, key);
    }
    for (String k : deep) {
      assertTrue(TOO_DEEP.contains(k), k + " raised RecursionTooDeepException");
    }
    assertTrue(deep.contains("rec.evenOdd(1000001)"), "1,000,001 levels raise RecursionTooDeepException");
  }
}
