// Values host code passes in (audit/java H4, H2, S2; Fixtures/JavaHost.lean).
// Values in their Lean type give Lean's results (tests/vectors/javahost.json,
// computed by Lean); values outside it (a negative Nat, a UInt8 of 300, a
// surrogate Char, a string with a lone surrogate, a Fin 3 of 7, null) are
// refused with an exception naming where they were passed, at any depth,
// instead of a result Lean cannot give (natFact(-1) was false for a theorem
// true of every Nat).
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import fixtures.JavaHost;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.function.BiFunction;
import java.util.function.Function;
import leanto.rt.Pair;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.function.Executable;

class HostChecksTest {
  private static BigInteger big(Object s) {
    return new BigInteger((String) s);
  }

  private static BigInteger n(long x) {
    return BigInteger.valueOf(x);
  }

  @SuppressWarnings("unchecked")
  private static Map<String, Map<String, Object>> cases() throws IOException {
    List<Map<String, Object>> cs =
        (List<Map<String, Object>>) Json.parse(Files.readString(Path.of("tests/vectors/javahost.json")));
    Map<String, Map<String, Object>> byKey = new HashMap<>();
    for (Map<String, Object> c : cs) byKey.put(c.get("fn") + " " + c.get("args"), c);
    return byKey;
  }

  /** The cases of the vectors, by function: Lean's results on values in their types. */
  @Test
  @SuppressWarnings("unchecked")
  void valuesInTheirLeanTypesGiveLeansResults() throws IOException {
    List<Map<String, Object>> cs =
        (List<Map<String, Object>>) Json.parse(Files.readString(Path.of("tests/vectors/javahost.json")));
    List<String> failures = new ArrayList<>();
    for (Map<String, Object> c : cs) {
      List<?> a = (List<?>) c.get("args");
      Object got = switch ((String) c.get("fn")) {
        case "natFact" -> JavaHost.natFact(big(a.get(0)));
        case "u8Fact" -> JavaHost.u8Fact(big(a.get(0)).longValueExact());
        case "u16Fact" -> JavaHost.u16Fact(big(a.get(0)).longValueExact());
        case "charFact" -> JavaHost.charFact(big(a.get(0)).intValueExact());
        case "strLen" -> JavaHost.strLen((String) a.get(0)).toString();
        case "nestedSum" -> JavaHost.nestedSum(new ArrayList<>(Arrays.asList(
            Optional.of(new Pair<>(n(5), 255L)), Optional.empty(), Optional.of(new Pair<>(n(0), 0L)),
            Optional.of(new Pair<>(BigInteger.TWO.pow(70), 1L))))).toString();
        case "mapSum" -> {
          HashMap<String, BigInteger> m = new HashMap<>();
          m.put("a", n(1));
          m.put("b", BigInteger.TWO.pow(65));
          yield JavaHost.mapSum(m).toString();
        }
        case "readingFact" -> JavaHost.readingFact(new JavaHost.Reading(big(a.get(0)), (String) a.get(1),
            ((List<?>) a.get(2)).stream().map(x -> big(x).longValueExact()).toList(), Optional.of((int) 'x')));
        case "boxSum" -> JavaHost.boxSum(JavaHost.boxNats(a.stream().map(HostChecksTest::big).toList())).toString();
        case "adder" -> JavaHost.adder(big(a.get(0))).apply(big(a.get(1))).toString();
        case "adder2" -> JavaHost.adder2(big(a.get(0))).apply(big(a.get(1)), big(a.get(2)).longValueExact()).toString();
        case "halve" -> JavaHost.halve(big(a.get(0))).toString();
        case "addAll" -> JavaHost.addAll(big(a.get(0)), a.subList(1, a.size()).stream().map(HostChecksTest::big).toList())
            .stream().map(BigInteger::toString).toList();
        default -> throw new IllegalArgumentException("unknown case " + c.get("fn"));
      };
      if (!c.get("result").equals(got)) failures.add(c.get("fn") + " " + a + ": got " + got + ", want " + c.get("result"));
    }
    assertEquals(List.of(), failures);
    assertEquals(32, cs.size());
  }

  private static void refused(Class<? extends RuntimeException> e, String where, Executable call) {
    String msg = assertThrows(e, call).getMessage();
    assertTrue(msg.startsWith(where), msg);
  }

  private static void invalid(String where, Executable call) {
    refused(IllegalArgumentException.class, where, call);
  }

  @Test
  void scalarsOutsideTheirLeanTypeAreRefused() throws IOException {
    // Lean: natFact n is true for every Nat; Java gave false for -1
    assertEquals(true, cases().get("natFact [0]").get("result"));
    invalid("Fixtures.JavaHost.natFact argument #1 n: -1 is not a Nat", () -> JavaHost.natFact(n(-1)));
    invalid("Fixtures.JavaHost.u8Fact argument #1 x: 300 is not a UInt8", () -> JavaHost.u8Fact(300));
    invalid("Fixtures.JavaHost.u8Fact argument #1 x: -1 is not a UInt8", () -> JavaHost.u8Fact(-1));
    invalid("Fixtures.JavaHost.u16Fact argument #1 x: 65536 is not a UInt16", () -> JavaHost.u16Fact(65536));
    invalid("Fixtures.JavaHost.charFact argument #1 c: U+D800 is not a Char", () -> JavaHost.charFact(0xD800));
    invalid("Fixtures.JavaHost.charFact argument #1 c: U+DFFF is not a Char", () -> JavaHost.charFact(0xDFFF));
    invalid("Fixtures.JavaHost.charFact argument #1 c: U+110000 is not a Char", () -> JavaHost.charFact(0x110000));
    invalid("Fixtures.JavaHost.charFact argument #1 c: U+FFFFFFFF is not a Char", () -> JavaHost.charFact(-1));
    invalid("Fixtures.JavaHost.strLen argument #1 s: a string with a lone surrogate", () -> JavaHost.strLen("a\uD800b"));
    invalid("Fixtures.JavaHost.strLen argument #1 s: a string with a lone surrogate",
        () -> JavaHost.strLen("x".repeat(100) + "\uDC00"));
    refused(NullPointerException.class, "Fixtures.JavaHost.natFact argument #1 n is null", () -> JavaHost.natFact(null));
    refused(NullPointerException.class, "Fixtures.JavaHost.strLen argument #1 s is null", () -> JavaHost.strLen(null));
    // a surrogate pair is one Char: fine
    assertEquals(cases().get("strLen [é😀]").get("result"), JavaHost.strLen("é😀").toString());
  }

  @Test
  void nestedValuesAreChecked() {
    List<Optional<Pair<BigInteger, Long>>> xs = new ArrayList<>();
    xs.add(Optional.of(new Pair<>(n(1), 2L)));
    xs.add(Optional.of(new Pair<>(n(-3), 2L)));
    invalid("Fixtures.JavaHost.nestedSum argument #1 xs[_].some.1: -3 is not a Nat", () -> JavaHost.nestedSum(xs));
    // an immutable list is checked too (once: then it is wrapped as a list leanto built)
    invalid("Fixtures.JavaHost.nestedSum argument #1 xs[_].some.2: 256 is not a UInt8",
        () -> JavaHost.nestedSum(List.of(Optional.of(new Pair<>(n(1), 256L)))));
    List<Optional<Pair<BigInteger, Long>>> withNull = new ArrayList<>();
    withNull.add(null);
    refused(NullPointerException.class, "Fixtures.JavaHost.nestedSum argument #1 xs[_] is null",
        () -> JavaHost.nestedSum(withNull));
    HashMap<String, BigInteger> m = new HashMap<>();
    m.put("a", n(-1));
    invalid("Fixtures.JavaHost.mapSum argument #1 m[_]: -1 is not a Nat", () -> JavaHost.mapSum(m));
    HashMap<String, BigInteger> k = new HashMap<>();
    k.put("\uD800", n(1));
    invalid("Fixtures.JavaHost.mapSum argument #1 m (a key): a string with a lone surrogate", () -> JavaHost.mapSum(k));
  }

  @Test
  void recordsCheckTheirComponents() {
    List<Long> ok = List.of(0L, 65535L);
    invalid("Fixtures.JavaHost.Reading.slot: 3 is not a Fin 3",
        () -> new JavaHost.Reading(n(3), "t", ok, Optional.empty()));
    invalid("Fixtures.JavaHost.Reading.slot: -1 is not a Fin 3",
        () -> new JavaHost.Reading(n(-1), "t", ok, Optional.empty()));
    invalid("Fixtures.JavaHost.Reading.sensor: a string with a lone surrogate",
        () -> new JavaHost.Reading(n(0), "\uDBFF", ok, Optional.empty()));
    invalid("Fixtures.JavaHost.Reading.values[_]: 65536 is not a UInt16",
        () -> new JavaHost.Reading(n(0), "t", List.of(65536L), Optional.empty()));
    invalid("Fixtures.JavaHost.Reading.mark.some: U+D800 is not a Char",
        () -> new JavaHost.Reading(n(0), "t", ok, Optional.of(0xD800)));
    refused(NullPointerException.class, "Fixtures.JavaHost.Reading.mark is null",
        () -> new JavaHost.Reading(n(0), "t", ok, null));
    // a record built by the generated code keeps its (checked) list: no copy on update
    JavaHost.Reading r = new JavaHost.Reading(n(2), "t", ok, Optional.empty());
    assertSame(r.values(), new JavaHost.Reading(r.slot(), "u", r.values(), r.mark()).values());
  }

  @Test
  void listsInsideAGenericValueAreCopied() {
    // H2's remaining gap: a host list held at a type parameter (`Box α`, `α × β`)
    ArrayList<BigInteger> host = new ArrayList<>(List.of(n(1), n(2)));
    JavaHost.Box<List<BigInteger>> kept = JavaHost.keepBox(new JavaHost.Box<>(host));
    List<BigInteger> first = JavaHost.firstOf(new Pair<>(host, "x"));
    assertNotSame(host, kept.val());
    host.set(0, n(50));
    host.add(n(3));
    assertEquals(List.of(n(1), n(2)), kept.val());
    assertEquals(List.of(n(1), n(2)), first);
    assertEquals(cases_boxSum(), JavaHost.boxSum(JavaHost.boxNats(List.of(n(1), n(2), n(3)))).toString());
  }

  private static Object cases_boxSum() {
    try {
      return cases().get("boxSum [1, 2, 3]").get("result");
    } catch (IOException e) {
      throw new IllegalStateException(e);
    }
  }

  @Test
  void aCurriedResultIsAFunction() throws IOException {
    // `def adder (k : Nat) : Nat → Nat := fun x => x + k` (audit/java S2)
    Function<BigInteger, BigInteger> add3 = JavaHost.adder(n(3));
    assertEquals(cases().get("adder [3, 4]").get("result"), add3.apply(n(4)).toString());
    BiFunction<BigInteger, Long, BigInteger> f = JavaHost.adder2(n(1));
    assertEquals(cases().get("adder2 [1, 2, 3]").get("result"), f.apply(n(2), 3L).toString());
    // each step checks its own arguments
    invalid("Fixtures.JavaHost.adder argument #1 k: -1 is not a Nat", () -> JavaHost.adder(n(-1)));
    invalid("Fixtures.JavaHost.adder argument #2 x: -4 is not a Nat", () -> add3.apply(n(-4)));
    invalid("Fixtures.JavaHost.adder2 argument #3 y: 256 is not a UInt8", () -> f.apply(n(2), 256L));
    // a definition by pattern matching stays a function of its argument
    assertEquals(cases().get("halve [9]").get("result"), JavaHost.halve(n(9)).toString());
  }
}
