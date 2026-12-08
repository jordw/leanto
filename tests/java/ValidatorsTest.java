// Luhn and IBAN validation (Examples/Validators.lean; port of
// tests/ts/validators.test.ts), against tests/vectors/validators.json.
import static org.junit.jupiter.api.Assertions.assertEquals;

import examples.Validators;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import leanto.rt.Rt;
import org.junit.jupiter.api.Test;

class ValidatorsTest {
  @SuppressWarnings("unchecked")
  static List<Map<String, Object>> vectors(String key) throws IOException {
    Map<String, Object> v = (Map<String, Object>) Json.parse(Files.readString(Path.of("tests/vectors/validators.json")));
    return (List<Map<String, Object>>) v.get(key);
  }

  @Test
  void luhnReproducesEveryLeanVerdictAndCheckDigit() throws IOException {
    List<Map<String, Object>> cases = vectors("luhn");
    assertEquals(110, cases.size());
    for (Map<String, Object> c : cases) {
      String s = (String) c.get("input");
      assertEquals(List.of(c.get("valid"), c.get("checkDigit")),
          List.of(Validators.luhnValid(s), Character.toString(Validators.luhnCheckDigit(s))), s);
    }
  }

  @Test
  void ibanReproducesEveryLeanVerdictAndCheckDigits() throws IOException {
    List<Map<String, Object>> cases = vectors("iban");
    assertEquals(81, cases.size());
    for (Map<String, Object> c : cases) {
      assertEquals(c.get("valid"), Validators.ibanValid((String) c.get("input")), (String) c.get("input"));
    }
    List<Map<String, Object>> checks = vectors("ibanCheckDigits");
    assertEquals(50, checks.size());
    for (Map<String, Object> c : checks) {
      String country = (String) c.get("country"), bban = (String) c.get("bban");
      String d = Validators.ibanCheckDigits(country, bban);
      assertEquals(List.of(c.get("checkDigits"), c.get("valid")),
          List.of(d, Validators.ibanValid(country + d + bban)), country + " " + bban);
    }
  }

  // Fixed-width integer fields (Examples/Validators.lean): fits-checks
  // (narrow-then-widen round trips), signed decimal parses that reject on
  // overflow, a Float-to-Int32 wire count, and the 8-bit frame's
  // length/checksum bytes (against tests/vectors/validators.json).
  @Test
  @SuppressWarnings("unchecked")
  void fixedWidthFields() throws IOException {
    for (Map<String, Object> c : vectors("fits")) {
      long v = Long.parseLong((String) c.get("v"));
      assertEquals(List.of(c.get("fitsI8"), c.get("fitsI16"), c.get("fitsI32")),
          List.of(Validators.fitsI8(v), Validators.fitsI16(v), Validators.fitsI32(v)), c.get("v").toString());
    }
    assertEquals(18, vectors("fits").size());
    for (Map<String, Object> c : vectors("parses")) {
      String s = (String) c.get("input");
      assertEquals(Arrays.asList(c.get("i8"), c.get("i16"), c.get("i32"), c.get("i64")),
          Arrays.asList(o(Validators.parseI8(s)), o(Validators.parseI16(s)), o(Validators.parseI32(s)), o(Validators.parseInt64(s))), s);
    }
    assertEquals(25, vectors("parses").size());
    for (Map<String, Object> c : vectors("floatToI32")) {
      double x = Rt.floatFromBits(Long.parseUnsignedLong((String) c.get("bits")));
      assertEquals(Long.parseLong((String) c.get("i32")), Validators.floatToI32(x), (String) c.get("x"));
    }
    assertEquals(11, vectors("floatToI32").size());
    for (Map<String, Object> c : vectors("bytes")) {
      String p = (String) c.get("payload");
      assertEquals(List.of(c.get("wireCount"), c.get("checksum")),
          List.of(String.valueOf(Validators.wireCount(p)), String.valueOf(Validators.byteChecksum(p))), p);
    }
    assertEquals(6, vectors("bytes").size());
    for (Map<String, Object> c : vectors("frames")) {
      assertEquals(c.get("valid"),
          Validators.frameValid(Long.parseLong((String) c.get("count")), Long.parseLong((String) c.get("checksum")), (String) c.get("payload")),
          c.toString());
    }
    assertEquals(6, vectors("frames").size());
  }

  static String o(Optional<Long> x) {
    return x.map(String::valueOf).orElse(null);
  }
}
