// Map versions (PMap) that host code keeps while it goes on updating the map
// (v0.4 plan item 13; TS audit #5). An update leaves the old version a note to
// undo it, and the line is cut every 2n + 16 notes, so a kept version costs
// O(n), not O(later updates) (memory: tests/perf/versions). Every kept version
// must still read its own entries: tests/vectors/mapversions.json, computed by
// Lean (tests/vectors/MapVersions.lean).
import static org.junit.jupiter.api.Assertions.assertEquals;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;
import leanto.rt.Rt;
import org.junit.jupiter.api.Test;

class MapVersionsTest {
  @SuppressWarnings("unchecked")
  private static Map<String, Object> vectors() throws IOException {
    return (Map<String, Object>) Json.parse(Files.readString(Path.of("tests/vectors/mapversions.json")));
  }

  private static List<List<String>> entries(Map<Long, Long> m) {
    List<List<String>> out = new ArrayList<>();
    new TreeMap<>(m).forEach((k, v) -> out.add(List.of(k.toString(), v.toString())));
    return out;
  }

  @SuppressWarnings("unchecked")
  private static List<Map<Long, Long>> versions(Map<String, Object> v) {
    Map<Long, Long> m = Rt.mapEmpty();
    List<Map<Long, Long>> out = new ArrayList<>();
    for (Object o : (List<Object>) v.get("ops")) {
      List<String> op = (List<String>) o;
      long k = Long.parseLong(op.get(0));
      m = op.get(1) == null ? Rt.mapErase(m, k) : Rt.mapInsert(m, k, Long.parseLong(op.get(1)));
      out.add(m);
    }
    return out;
  }

  @Test
  @SuppressWarnings("unchecked")
  void everyKeptVersionReadsItsEntries() throws IOException {
    var v = vectors();
    var vs = versions(v);
    var want = (List<Object>) v.get("versions");
    // newest first, then oldest first: both orders rebuild through notes
    int half = vs.size() / 2;
    for (int i = vs.size() - 1; i >= half; i--) assertEquals(want.get(i), entries(vs.get(i)), "version " + i);
    for (int i = 0; i < half; i++) assertEquals(want.get(i), entries(vs.get(i)), "version " + i);
  }

  @Test
  @SuppressWarnings("unchecked")
  void anOldVersionUpdatesAfterTheNewestMovedOn() throws IOException {
    var v = vectors();
    var vs = versions(v);
    for (Object o : (List<Object>) v.get("branches")) {
      var b = (Map<String, Object>) o;
      int i = Integer.parseInt((String) b.get("i"));
      assertEquals(b.get("entries"), entries(Rt.mapInsert(vs.get(i), 99L, (long) i)), "version " + i + " with 99");
    }
  }

  private static Map<Long, Long> bump(Map<Long, Long> m, long k) {
    return Rt.mapInsert(m, k, Rt.mapGetD(m, k, 0L) + 1);
  }

  @Test
  @SuppressWarnings("unchecked")
  void aKeptVersionAfterManyUpdates() throws IOException {
    var b = (Map<String, Object>) vectors().get("bump");
    Map<Long, Long> kept = Rt.mapEmpty();
    for (long k = 0; k < 10; k++) kept = bump(kept, k);
    var m = kept;
    int bumps = Integer.parseInt((String) b.get("bumps"));
    for (int i = 0; i < bumps; i++) m = bump(m, i % 10);
    assertEquals(b.get("final"), entries(m));
    assertEquals(b.get("kept"), entries(kept));
  }
}
