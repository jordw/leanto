// Type classes (Fixtures/Classes.lean; port of tests/ts/classes.test.ts):
// host code passes a dictionary of its own to a generic function. The
// functions' results on Lean values are Lean's, replayed in every language
// (Fixtures/Replay/Classes.lean).
import static org.junit.jupiter.api.Assertions.assertEquals;

import fixtures.Classes;
import java.util.List;
import lean.Lean;
import org.junit.jupiter.api.Test;

class ClassesTest {
  @Test
  void hostCodePassesTheBEqDictionaryItself() {
    assertEquals(T.n(2), Classes.countEq(new Lean.BEq<String>((a, b) -> a.equals(b)), "x", List.of("x", "y", "x")));
  }
}
