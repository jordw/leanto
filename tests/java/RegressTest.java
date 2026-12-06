// Regressions found by the VERINA corpus and by code reviews
// (Fixtures/Regress.lean): what a host sees beyond the results, which
// Fixtures/Replay/Regress.lean checks in every language (ReplayTest.java).
import static org.junit.jupiter.api.Assertions.assertEquals;

import fixtures.Regress;
import java.util.List;
import org.junit.jupiter.api.Test;

class RegressTest {
  /** The lines `f` prints on `System.err`. */
  static List<String> stderrOf(Runnable f) {
    java.io.ByteArrayOutputStream buf = new java.io.ByteArrayOutputStream();
    java.io.PrintStream orig = System.err;
    System.setErr(new java.io.PrintStream(buf, true, java.nio.charset.StandardCharsets.UTF_8));
    try {
      f.run();
    } finally {
      System.setErr(orig);
    }
    String s = buf.toString(java.nio.charset.StandardCharsets.UTF_8);
    return s.isEmpty() ? List.of() : List.of(s.split("\\R"));
  }

  @Test
  void bangAccessorsPrintLeansPanicMessage() {
    assertEquals(List.of("PANIC at List.get!Internal Init.GetElem:333:18: invalid index", "Error: index out of bounds", "PANIC at Array.eraseIdx! Init.Data.Array.Basic:1874:47: invalid index", "Error: index out of bounds"), stderrOf(() -> {
      Regress.bangList(T.ns(1, 2), T.n(5));
      Regress.bangArr(T.ns(1, 2), T.n(5));
      Regress.eraseBang(T.ns(1, 2), T.n(5));
      Regress.setBang(T.ns(1, 2), T.n(5));
    }));
    assertEquals(List.of(), stderrOf(() -> {
      Regress.bangList(T.ns(1, 2), T.n(1));
      Regress.bangArr(T.ns(1, 2), T.n(0));
      Regress.eraseBang(T.ns(1, 2), T.n(0));
      Regress.setBang(T.ns(1, 2), T.n(1));
    }));
  }
}
