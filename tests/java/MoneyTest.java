// Money formatting and parsing (Examples/Money.lean; port of
// tests/ts/money.test.ts), against tests/vectors/money.json.
import static org.junit.jupiter.api.Assertions.assertEquals;

import examples.Money;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import org.junit.jupiter.api.Test;

class MoneyTest {
  @SuppressWarnings("unchecked")
  static Map<String, Object> vectors() throws IOException {
    return (Map<String, Object>) Json.parse(Files.readString(Path.of("tests/vectors/money.json")));
  }

  static String str(Optional<BigInteger> x) {
    return x.map(BigInteger::toString).orElse(null);
  }

  @Test
  @SuppressWarnings("unchecked")
  void formatAndParseReproduceEveryLeanAmount() throws IOException {
    List<Map<String, Object>> cases = (List<Map<String, Object>>) vectors().get("format");
    assertEquals(346, cases.size());
    for (Map<String, Object> c : cases) {
      String s = Money.format(new BigInteger((String) c.get("cents")));
      assertEquals(Arrays.asList(c.get("format"), c.get("parse"), c.get("parsePlain")),
          Arrays.asList(s, str(Money.parse(s)), str(Money.parse((String) c.get("plain")))), (String) c.get("cents"));
    }
  }

  @Test
  @SuppressWarnings("unchecked")
  void parseAcceptsAndRejectsAsLeanDoes() throws IOException {
    List<Map<String, Object>> cases = (List<Map<String, Object>>) vectors().get("parse");
    assertEquals(63, cases.size());
    for (Map<String, Object> c : cases) {
      assertEquals(c.get("parse"), str(Money.parse((String) c.get("input"))), (String) c.get("input"));
    }
  }
}
