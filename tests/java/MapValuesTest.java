// Arrays held in HashMap values (Fixtures/MapValues.lean): host code steps
// a map of rooms one event at a time and keeps what each call hands out (a
// room's old log, the old map); every value must stay as Lean says while
// later calls run (tests/vectors/MapValues.lean).
import static org.junit.jupiter.api.Assertions.assertEquals;

import fixtures.MapValues;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import leanto.rt.Pair;
import org.junit.jupiter.api.Test;

class MapValuesTest {
  static List<String> strs(List<BigInteger> xs) {
    return xs.stream().map(BigInteger::toString).toList();
  }

  static List<List<Object>> dumpJ(List<Pair<BigInteger, List<BigInteger>>> d) {
    List<List<Object>> out = new ArrayList<>();
    for (var p : d) out.add(List.of(p.fst().toString(), strs(p.snd())));
    return out;
  }

  @Test
  @SuppressWarnings("unchecked")
  void roomsInAMapSteppedFromHostCodeAreLeans() throws IOException {
    var cases = (List<Map<String, Object>>) Json.parse(Files.readString(Path.of("tests/vectors/mapvalues.json")));
    for (var c : cases) {
      var events = (List<List<String>>) c.get("events");
      String at = events.toString();
      List<MapValues.Ev> evs = new ArrayList<>();
      MapValues.State s = MapValues.init(), p = MapValues.init(), q = MapValues.init();
      List<List<BigInteger>> peeks = new ArrayList<>();
      List<Map<BigInteger, MapValues.Room>> keeps = new ArrayList<>();
      for (var e : events) {
        var ev = MapValues.mkEv(new BigInteger(e.get(0)), new BigInteger(e.get(1)), new BigInteger(e.get(2)), new BigInteger(e.get(3)));
        evs.add(ev);
        s = MapValues.step(s, ev);
        if (e.get(0).equals("0")) {
          var pr = MapValues.bookPeek(p, new BigInteger(e.get(1)), new BigInteger(e.get(3)));
          p = pr.fst();
          peeks.add(pr.snd());
          var kr = MapValues.bookKeep(q, new BigInteger(e.get(1)), new BigInteger(e.get(3)));
          q = kr.fst();
          keeps.add(kr.snd());
        }
      }
      assertEquals(c.get("rooms"), dumpJ(MapValues.dump(s)), at);
      assertEquals(c.get("n"), s.n().toString(), at);
      assertEquals(c.get("rooms"), dumpJ(MapValues.dump(MapValues.run(MapValues.init(), evs))), at);
      assertEquals(c.get("peek"), dumpJ(MapValues.dump(p)), at);
      assertEquals(c.get("peeks"), peeks.stream().map(MapValuesTest::strs).toList(), at);
      assertEquals(c.get("keep"), dumpJ(MapValues.dump(q)), at);
      assertEquals(c.get("keeps"), keeps.stream().map(m -> dumpJ(MapValues.dumpMap(m))).toList(), at);
    }
  }
}
