// Decoders of refined types (Fixtures.Refined, audit finding H5; port of
// tests/ts/refined.test.ts): every case of tests/vectors/refined.json (Lean's
// verdicts, tests/vectors/Refined.lean) is decoded; a value Lean has must
// decode, encode back to the same text and give Lean's result; JSON no Lean
// value encodes to must throw DecodeError with the message Lean gives.
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;

import fixtures.Refined;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import java.util.function.Function;
import leanto.rt.Codec;
import leanto.rt.DecodeError;
import org.junit.jupiter.api.Test;

class RefinedTest {
  /** A type's codec and the function whose result Lean gives (as the vectors write it), or null. */
  private record T<V>(Codec<V> codec, Function<V, Object> f) {
    void check(Map<String, Object> c) {
      String json = (String) c.get("json");
      String label = c.get("type") + " " + json;
      if (c.containsKey("error")) {
        DecodeError e = assertThrows(DecodeError.class, () -> codec.decode(json), label);
        assertEquals(c.get("error"), e.getMessage(), label);
      } else {
        V v = codec.decode(json);
        assertEquals(json, codec.encode(v), label);
        assertEquals(c.get("result"), f == null ? null : f.apply(v), label);
      }
    }
  }

  private static final List<BigInteger> XS =
      List.of(BigInteger.valueOf(10), BigInteger.valueOf(20), BigInteger.valueOf(30), BigInteger.valueOf(40));

  private static final Map<String, T<?>> TYPES = Map.of(
      "Table", new T<>(Refined.Table.CODEC, t -> Refined.atCursor(t).toString()),
      "Grid", new T<>(Refined.Grid.CODEC, null),
      "Pos", new T<>(Refined.Pos.CODEC, Refined::posFact),
      "Range", new T<>(Refined.Range.CODEC, r -> Refined.Range_width(r).toString()),
      "Cursor", new T<>(Refined.Cursor.CODEC, c -> Refined.Cursor_at(XS, c).toString()),
      "Evens", new T<>(Refined.Evens.CODEC, null),
      "Shape", new T<>(Refined.Shape.CODEC, s -> Refined.Shape_area(s).toString()),
      "Boxes", new T<>(Refined.Boxes.CODEC, null));

  @Test
  @SuppressWarnings("unchecked")
  void decodersAcceptAndRejectAsLeanDoes() throws IOException {
    var cases = (List<Map<String, Object>>) Json.parse(Files.readString(Path.of("tests/vectors/refined.json")));
    for (var c : cases) TYPES.get((String) c.get("type")).check(c);
  }
}
