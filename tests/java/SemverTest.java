// Semantic versioning (Examples/Semver.lean; port of tests/ts/semver.test.ts):
// parsing, precedence and ranges are generated from Lean. Every case must
// match Lean's own result (tests/vectors/semver.json, from
// tests/vectors/Semver.lean).
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import examples.Semver;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import org.junit.jupiter.api.Test;

class SemverTest {
  @SuppressWarnings("unchecked")
  static Map<String, Object> vectors() throws IOException {
    return (Map<String, Object>) Json.parse(Files.readString(Path.of("tests/vectors/semver.json")));
  }

  @SuppressWarnings("unchecked")
  static List<Map<String, Object>> cases(String key) throws IOException {
    return (List<Map<String, Object>>) vectors().get(key);
  }

  static Map<String, Object> ident(Semver.Ident i) {
    return switch (i) {
      case Semver.Ident.Num n -> Map.of("num", n.n().toString());
      case Semver.Ident.Alnum a -> Map.of("alnum", a.s());
    };
  }

  static Map<String, Object> json(Semver.Version v) {
    Map<String, Object> out = new LinkedHashMap<>();
    out.put("major", v.major().toString());
    out.put("minor", v.minor().toString());
    out.put("patch", v.patch().toString());
    out.put("pre", v.pre().stream().map(SemverTest::ident).toList());
    out.put("build", v.build());
    out.put("printed", Semver.Version_toString(v));
    return out;
  }

  static Semver.Version parsed(Object s) {
    Optional<Semver.Version> v = Semver.Version_parse((String) s);
    assertTrue(v.isPresent(), s + " parses");
    return v.get();
  }

  @Test
  void parseAndPrint() throws IOException {
    List<Map<String, Object>> cs = cases("parse");
    assertEquals(69, cs.size());
    for (Map<String, Object> c : cs) {
      Object got = Semver.Version_parse((String) c.get("input")).map(SemverTest::json).orElse(null);
      assertEquals(c.get("result"), got, String.valueOf(c.get("input")));
    }
  }

  @Test
  void precedence() throws IOException {
    List<Map<String, Object>> cs = cases("compare");
    assertEquals(1024, cs.size());
    for (Map<String, Object> c : cs) {
      assertEquals(c.get("result"), Semver.Version_compare(parsed(c.get("a")), parsed(c.get("b"))).name(),
          c.get("a") + " vs " + c.get("b"));
    }
  }

  @Test
  void ranges() throws IOException {
    for (Map<String, Object> c : cases("ranges")) {
      assertEquals(c.get("valid"), Semver.Range_parse((String) c.get("range")).isPresent(), String.valueOf(c.get("range")));
    }
    List<Map<String, Object>> cs = cases("satisfies");
    assertEquals(999, cs.size());
    for (Map<String, Object> c : cs) {
      assertEquals(c.get("result"), Semver.satisfies((String) c.get("range"), parsed(c.get("version"))),
          c.get("version") + " in " + c.get("range"));
    }
  }
}
