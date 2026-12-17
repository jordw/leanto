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

  // Whole-number money ops (Examples/Money.lean): convert at a rate, apply a
  // percentage, split, add and sum a ledger (against tests/vectors/money.json).
  @Test
  @SuppressWarnings("unchecked")
  void moneyOps() throws IOException {
    List<Map<String, Object>> conv = (List<Map<String, Object>>) vectors().get("convert");
    assertEquals(240, conv.size());
    for (Map<String, Object> c : conv)
      assertEquals(new BigInteger((String) c.get("convert")),
          Money.convertCents(new BigInteger((String) c.get("a")), new BigInteger((String) c.get("b"))), c.toString());
    List<Map<String, Object>> pct = (List<Map<String, Object>>) vectors().get("percent");
    assertEquals(240, pct.size());
    for (Map<String, Object> c : pct)
      assertEquals(new BigInteger((String) c.get("percent")),
          Money.percentOf(new BigInteger((String) c.get("a")), new BigInteger((String) c.get("b"))), c.toString());
    List<Map<String, Object>> split = (List<Map<String, Object>>) vectors().get("split");
    assertEquals(140, split.size());
    for (Map<String, Object> c : split) {
      BigInteger amount = new BigInteger((String) c.get("amount")), n = new BigInteger((String) c.get("n"));
      assertEquals(new BigInteger((String) c.get("split")), Money.splitCharge(amount, n));
      assertEquals(new BigInteger((String) c.get("remainder")), Money.chargeRemainder(amount, n));
    }
    List<Map<String, Object>> add = (List<Map<String, Object>>) vectors().get("add");
    assertEquals(60, add.size());
    for (Map<String, Object> c : add)
      assertEquals(new BigInteger((String) c.get("sum")),
          Money.centsAdd(new BigInteger((String) c.get("a")), new BigInteger((String) c.get("b"))), (String) c.get("a"));
    List<Map<String, Object>> ledger = (List<Map<String, Object>>) vectors().get("ledger");
    assertEquals(4, ledger.size());
    for (Map<String, Object> c : ledger) {
      List<BigInteger> charges = ((List<String>) c.get("charges")).stream()
          .map(BigInteger::new).collect(Collectors.toList());
      assertEquals(new BigInteger((String) c.get("balance")), Money.ledgerBalance(charges), c.get("charges").toString());
    }
  }
}
