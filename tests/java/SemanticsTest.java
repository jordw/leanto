// The semantics every runtime must preserve (docs/design.md §3.4;
// Fixtures/Semantics.lean), replayed from tests/vectors/semantics.json, whose
// expected values Lean computed (tests/vectors/Semantics.lean): Nat truncating
// subtraction, division and modulo by zero, Euclidean Int division, UIntN
// wrapping and shifts modulo the width, unsigned UInt64 above 2^63 (on
// `long`), String.length in code points, and Java-specific shapes (boxed `==`,
// an enum `switch` into a join point, simultaneous assignment, closures built
// in loops).
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import fixtures.Semantics;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import leanto.rt.Pair;
import org.junit.jupiter.api.Test;

class SemanticsTest {
  static BigInteger big(Object s) {
    return new BigInteger((String) s);
  }

  static long u(Object s) {
    return Long.parseUnsignedLong((String) s);
  }

  static List<BigInteger> bigs(Object xs) {
    return ((List<?>) xs).stream().map(SemanticsTest::big).toList();
  }

  static List<Pair<BigInteger, BigInteger>> pairs(Object xs) {
    return ((List<?>) xs).stream().map(p -> new Pair<>(big(((List<?>) p).get(0)), big(((List<?>) p).get(1)))).toList();
  }

  /** A `Char` is a code point (`int`). */
  static int cp(Object s) {
    return ((String) s).codePointAt(0);
  }

  static List<Integer> cps(Object xs) {
    return ((List<?>) xs).stream().map(SemanticsTest::cp).toList();
  }

  static List<Long> us(Object xs) {
    return ((List<?>) xs).stream().map(SemanticsTest::u).toList();
  }

  /** A result as the vectors encode it: a right-nested Pair is a flat array. */
  static Object json(Object v) {
    if (v instanceof Pair<?, ?> p) {
      List<Object> out = new ArrayList<>();
      out.add(json(p.fst()));
      Object rest = json(p.snd());
      if (p.snd() instanceof Pair<?, ?>) out.addAll((List<?>) rest);
      else out.add(rest);
      return out;
    }
    if (v instanceof List<?> xs) return xs.stream().map(SemanticsTest::json).toList();
    if (v instanceof Optional<?> o) return o.map(SemanticsTest::json).orElse(null);
    if (v instanceof Long l) return Long.toUnsignedString(l);
    if (v instanceof Integer c) return Character.toString(c);
    if (v instanceof BigInteger n) return n.toString();
    return v;
  }

  static Object run(String fn, List<?> a) {
    return switch (fn) {
      case "natArith" -> Semantics.natArith(big(a.get(0)), big(a.get(1)));
      case "natCmp" -> Semantics.natCmp(big(a.get(0)), big(a.get(1)));
      case "natShifts" -> Semantics.natShifts(big(a.get(0)), big(a.get(1)));
      case "natBits" -> Semantics.natBits(big(a.get(0)), big(a.get(1)));
      case "natPow" -> Semantics.natPow(big(a.get(0)), big(a.get(1)));
      case "intArith" -> Semantics.intArith(big(a.get(0)), big(a.get(1)));
      case "intCmp" -> Semantics.intCmp(big(a.get(0)), big(a.get(1)));
      case "intUnary" -> Semantics.intUnary(big(a.get(0)));
      case "u8Arith" -> Semantics.u8Arith(u(a.get(0)), u(a.get(1)));
      case "u8Bits" -> Semantics.u8Bits(u(a.get(0)), u(a.get(1)));
      case "u8Cmp" -> Semantics.u8Cmp(u(a.get(0)), u(a.get(1)));
      case "u8Unary" -> Semantics.u8Unary(u(a.get(0)));
      case "u8OfNat" -> Semantics.u8OfNat(big(a.get(0)));
      case "u16Arith" -> Semantics.u16Arith(u(a.get(0)), u(a.get(1)));
      case "u16Bits" -> Semantics.u16Bits(u(a.get(0)), u(a.get(1)));
      case "u16Cmp" -> Semantics.u16Cmp(u(a.get(0)), u(a.get(1)));
      case "u16Unary" -> Semantics.u16Unary(u(a.get(0)));
      case "u16OfNat" -> Semantics.u16OfNat(big(a.get(0)));
      case "u32Arith" -> Semantics.u32Arith(u(a.get(0)), u(a.get(1)));
      case "u32Bits" -> Semantics.u32Bits(u(a.get(0)), u(a.get(1)));
      case "u32Cmp" -> Semantics.u32Cmp(u(a.get(0)), u(a.get(1)));
      case "u32Unary" -> Semantics.u32Unary(u(a.get(0)));
      case "u32OfNat" -> Semantics.u32OfNat(big(a.get(0)));
      case "u64Arith" -> Semantics.u64Arith(u(a.get(0)), u(a.get(1)));
      case "u64Bits" -> Semantics.u64Bits(u(a.get(0)), u(a.get(1)));
      case "u64Cmp" -> Semantics.u64Cmp(u(a.get(0)), u(a.get(1)));
      case "u64Unary" -> Semantics.u64Unary(u(a.get(0)));
      case "u64OfNat" -> Semantics.u64OfNat(big(a.get(0)));
      case "u64PairsEq" -> Semantics.u64PairsEq(us(a.get(0)), us(a.get(1)));
      case "strLen" -> Semantics.strLen((String) a.get(0));
      case "pick" -> Semantics.pick(Semantics.Color.valueOf((String) a.get(0)), big(a.get(1)));
      case "swapLoop" -> Semantics.swapLoop(big(a.get(0)), big(a.get(1)), big(a.get(2)));
      case "captureLoop" -> Semantics.captureLoop(bigs(a.get(0)));
      case "closures" -> Semantics.closures(bigs(a.get(0)));
      case "selfRefs" -> Semantics.selfRefs(bigs(a.get(0)));
      case "adders" -> Semantics.adders(bigs(a.get(0)), big(a.get(1)));
      case "pickers" -> Semantics.pickers(bigs(a.get(0)), big(a.get(1)));
      case "strChars" -> Semantics.strChars((String) a.get(0));
      case "strOfChars" -> Semantics.strOfChars(cps(a.get(0)));
      case "strUpper" -> Semantics.strUpper((String) a.get(0));
      case "strPush" -> Semantics.strPush((String) a.get(0), cp(a.get(1)));
      case "strSplitOn" -> Semantics.strSplitOn((String) a.get(0), (String) a.get(1));
      case "charsOps" -> Semantics.charsOps((String) a.get(0), cp(a.get(1)));
      case "charCode" -> Semantics.charCode(cp(a.get(0)));
      case "charOfNat" -> Semantics.charOfNat(big(a.get(0)));
      case "charCmp" -> Semantics.charCmp(cp(a.get(0)), cp(a.get(1)));
      case "charVsLits" -> Semantics.charVsLits(cp(a.get(0)));
      case "charClass" -> Semantics.charClass(cp(a.get(0)));
      case "charCase" -> Semantics.charCase(cp(a.get(0)));
      case "bangs" -> Semantics.bangs(bigs(a.get(0)), big(a.get(1)));
      case "arrBang" -> Semantics.arrBang(((List<?>) a.get(0)).stream().map(x -> (String) x).toList(), big(a.get(1)));
      case "optBang" -> Semantics.optBang(a.get(0) == null ? java.util.Optional.empty() : java.util.Optional.of(big(a.get(0))));
      case "panicStr" -> Semantics.panicStr(big(a.get(0)));
      case "panicTail" -> Semantics.panicTail(bigs(a.get(0)));
      case "panicChar" -> Semantics.panicChar((String) a.get(0));
      case "setOps" -> Semantics.setOps(bigs(a.get(0)), bigs(a.get(1)));
      case "distinctChars" -> Semantics.distinctChars((String) a.get(0));
      case "foldrOps" -> Semantics.foldrOps(bigs(a.get(0)));
      case "idxOps" -> Semantics.idxOps(bigs(a.get(0)));
      case "setAlgebra" -> Semantics.setAlgebra(bigs(a.get(0)), bigs(a.get(1)));
      case "mapAlgebra" -> Semantics.mapAlgebra(pairs(a.get(0)), pairs(a.get(1)));
      case "orderFree" -> Semantics.orderFree(bigs(a.get(0)), ((List<?>) a.get(1)).stream()
          .map(p -> new Pair<>((String) ((List<?>) p).get(0), big(((List<?>) p).get(1)))).toList());
      case "valueKeys" -> Semantics.valueKeys(pairs(a.get(0)), ((List<?>) a.get(1)).stream()
          .map(p -> new Pair<>((String) ((List<?>) p).get(0), big(((List<?>) p).get(1)))).toList());
      default -> throw new IllegalArgumentException("unknown fn " + fn);
    };
  }

  @Test
  @SuppressWarnings("unchecked")
  void everyCaseMatchesLean() throws IOException {
    List<Map<String, Object>> cases =
        (List<Map<String, Object>>) Json.parse(Files.readString(Path.of("tests/vectors/semantics.json")));
    assertTrue(cases.size() > 7000, cases.size() + " cases");
    List<String> failures = new ArrayList<>();
    for (Map<String, Object> c : cases) {
      String fn = (String) c.get("fn");
      List<?> args = (List<?>) c.get("args");
      Object got = json(run(fn, args));
      if (!c.get("result").equals(got)) failures.add(fn + " " + args + ": got " + got + ", want " + c.get("result"));
    }
    assertEquals(List.of(), failures);
  }
}
