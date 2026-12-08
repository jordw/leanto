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
import java.util.stream.Collectors;
import leanto.rt.Rt;
import org.junit.jupiter.api.Test;

class MoneyTest {
  @SuppressWarnings("unchecked")
  static Map<String, Object> vectors() throws IOException {
    return (Map<String, Object>) Json.parse(Files.readString(Path.of("tests/vectors/money.json")));
  }

  static String str(Optional<BigInteger> x) {
    return x.map(BigInteger::toString).orElse(null);
  }

  // reconstruct the exact double from its IEEE-754 bits (`Float.toString` is
  // C `%f` and does not round-trip 5e-324/1e300)
  static double fbits(String bits) {
    return Rt.floatFromBits(Long.parseUnsignedLong(bits));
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

  // Float and Int64 money ops (Examples/Money.lean): round to a cent, convert
  // at a Float rate, apply a percentage, truncating splits, and the wrapping
  // ledger (against tests/vectors/money.json).
  @Test
  @SuppressWarnings("unchecked")
  void floatInt64MoneyOps() throws IOException {
    List<Map<String, Object>> round = (List<Map<String, Object>>) vectors().get("round");
    assertEquals(17, round.size());
    for (Map<String, Object> c : round)
      assertEquals(Long.parseLong((String) c.get("round")), Money.roundCents(fbits((String) c.get("bits"))), (String) c.get("x"));
    List<Map<String, Object>> conv = (List<Map<String, Object>>) vectors().get("convert");
    assertEquals(12, conv.size());
    for (Map<String, Object> c : conv)
      assertEquals(Long.parseLong((String) c.get("convert")),
          Money.convertCents(Long.parseLong((String) c.get("amount")), fbits((String) c.get("rateBits"))), (String) c.get("rate"));
    List<Map<String, Object>> pct = (List<Map<String, Object>>) vectors().get("percent");
    assertEquals(10, pct.size());
    for (Map<String, Object> c : pct)
      assertEquals(Long.parseLong((String) c.get("percent")),
          Money.percentOf(Long.parseLong((String) c.get("amount")), fbits((String) c.get("pctBits"))), (String) c.get("pct"));
    List<Map<String, Object>> split = (List<Map<String, Object>>) vectors().get("split");
    assertEquals(10, split.size());
    for (Map<String, Object> c : split) {
      long amount = Long.parseLong((String) c.get("amount")), n = Long.parseLong((String) c.get("n"));
      assertEquals(Long.parseLong((String) c.get("split")), Money.splitCharge(amount, n));
      assertEquals(Long.parseLong((String) c.get("remainder")), Money.chargeRemainder(amount, n));
    }
    List<Map<String, Object>> add = (List<Map<String, Object>>) vectors().get("add");
    assertEquals(6, add.size());
    for (Map<String, Object> c : add)
      assertEquals(Long.parseLong((String) c.get("sum")),
          Money.centsAdd(Long.parseLong((String) c.get("a")), Long.parseLong((String) c.get("b"))), (String) c.get("a"));
    List<Map<String, Object>> ledger = (List<Map<String, Object>>) vectors().get("ledger");
    assertEquals(4, ledger.size());
    for (Map<String, Object> c : ledger) {
      List<Long> charges = ((List<String>) c.get("charges")).stream()
          .map(Long::parseLong).collect(Collectors.toList());
      assertEquals(Long.parseLong((String) c.get("balance")), Money.ledgerBalance(charges), c.get("charges").toString());
    }
  }
}
