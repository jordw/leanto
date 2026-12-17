// Conformance: every seeded simulation in vectors/billing.json, computed by
// Lean, must come out the same from the generated Java. Compiled with the
// repo's tests/java/Json.java; exits 1 on the first difference.
import gen.Billing;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;

public final class Conformance {
  private Conformance() {}

  public static void main(String[] args) throws Exception {
    List<?> vectors = (List<?>) Json.parse(Files.readString(Path.of(args[0])));
    for (Object o : vectors) {
      Map<?, ?> v = (Map<?, ?>) o;
      String seed = (String) v.get("seed"), steps = (String) v.get("steps");
      String got = Billing.runSummary(Billing.simulate(Long.parseUnsignedLong(seed),
          new BigInteger((String) v.get("failPct")), new BigInteger(steps)));
      if (!got.equals(v.get("summary"))) {
        System.err.println("billing: seed " + seed + ", " + steps + " steps differs from Lean");
        System.exit(1);
      }
    }
    System.out.println("billing: " + vectors.size() + " simulated runs match Lean");
  }
}
