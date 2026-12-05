import java.math.BigInteger;
import probe.Fuzz;

/** Java's side of the differential fuzz (Probe/Fuzz.lean): prints every result. */
public class ProbeFuzz {
  public static void main(String[] a) {
    BigInteger n = new BigInteger(a.length > 0 ? a[0] : "2000");
    for (var xs : java.util.List.of(Fuzz.strAll(n), Fuzz.intAll(n), Fuzz.natAll(n), Fuzz.uintAll(n))) {
      for (String l : xs) System.out.println(l);
    }
  }
}
