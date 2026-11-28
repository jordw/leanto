// Edge cases of Lean semantics (Examples/Edge.lean), replayed against Lean's
// own results (tests/vectors/edge.json, from tests/vectors/Edge.lean):
// unsigned UInt64 on `long`, shifts modulo the width, Nat/Int division and
// modulo by zero, Euclidean Int division, String.length in code points, and
// Java-specific shapes (boxed `==`, enum `switch` into a join point,
// simultaneous assignment, closures built in loops).
import static org.junit.jupiter.api.Assertions.assertEquals;

import examples.Edge;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import leanto.rt.Pair;
import org.junit.jupiter.api.Test;

class EdgeTest {
  static BigInteger big(Object s) {
    return new BigInteger((String) s);
  }

  static long u(Object s) {
    return Long.parseUnsignedLong((String) s);
  }

  static List<BigInteger> bigs(Object xs) {
    return ((List<?>) xs).stream().map(EdgeTest::big).toList();
  }

  static List<Long> us(Object xs) {
    return ((List<?>) xs).stream().map(EdgeTest::u).toList();
  }

  /** A result as the vectors encode it: a right-nested Pair is a flat array. */
  static Object json(Object v) {
    if (v instanceof Pair<?, ?> p) {
      List<Object> out = new java.util.ArrayList<>();
      out.add(json(p.fst()));
      Object rest = json(p.snd());
      if (p.snd() instanceof Pair<?, ?>) out.addAll((List<?>) rest);
      else out.add(rest);
      return out;
    }
    if (v instanceof List<?> xs) return xs.stream().map(EdgeTest::json).toList();
    if (v instanceof Long l) return Long.toUnsignedString(l);
    if (v instanceof BigInteger n) return n.toString();
    return v;
  }

  static Object run(String fn, List<?> a) {
    return switch (fn) {
      case "u64Ops" -> Edge.u64Ops(u(a.get(0)), u(a.get(1)));
      case "u64Shift" -> Edge.u64Shift(u(a.get(0)), u(a.get(1)));
      case "u32Shift" -> Edge.u32Shift(u(a.get(0)), u(a.get(1)));
      case "u8Not" -> Edge.u8Not(u(a.get(0)));
      case "u64OfNat" -> Edge.u64OfNat(big(a.get(0)));
      case "u64Arith" -> Edge.u64Arith(u(a.get(0)), u(a.get(1)));
      case "u64PairsEq" -> Edge.u64PairsEq(us(a.get(0)), us(a.get(1)));
      case "natOps" -> Edge.natOps(big(a.get(0)), big(a.get(1)));
      case "natShifts" -> Edge.natShifts(big(a.get(0)), big(a.get(1)));
      case "intOps" -> Edge.intOps(big(a.get(0)), big(a.get(1)));
      case "strLen" -> Edge.strLen((String) a.get(0));
      case "pick" -> Edge.pick(Edge.Color.valueOf((String) a.get(0)), big(a.get(1)));
      case "swapLoop" -> Edge.swapLoop(big(a.get(0)), big(a.get(1)), big(a.get(2)));
      case "captureLoop" -> Edge.captureLoop(bigs(a.get(0)));
      case "closures" -> Edge.closures(bigs(a.get(0)));
      case "selfRefs" -> Edge.selfRefs(bigs(a.get(0)));
      default -> throw new IllegalArgumentException(fn);
    };
  }

  @Test
  @SuppressWarnings("unchecked")
  void everyCaseMatchesLean() throws IOException {
    List<Map<String, Object>> cases =
        (List<Map<String, Object>>) Json.parse(Files.readString(Path.of("tests/vectors/edge.json")));
    assertEquals(71, cases.size());
    for (Map<String, Object> c : cases) {
      String fn = (String) c.get("fn");
      List<?> args = (List<?>) c.get("args");
      assertEquals(c.get("result"), json(run(fn, args)), fn + " " + args);
    }
  }
}
