import java.util.List;
import probe.Keys;

public class ProbeKeys {
  public static void main(String[] a) {
    Show.p(Keys.ciEq("Ab", "aB"));
    Show.p(Keys.ciMap("Ab", "aB"));
    Show.p(Keys.ciContains("Ab", "aB"));
    Show.p(Keys.ciSet("Ab", "aB"));
    Show.p(Keys.kMap(java.math.BigInteger.valueOf(3)));
    Show.p(Keys.pairKey(java.math.BigInteger.valueOf(-3), "𝄞x"));
    Show.p(Keys.pCmp("", "𝄞", java.math.BigInteger.ONE, java.math.BigInteger.ONE));
    Show.p(Keys.byLenSort(List.of("ccc", "a", "bb", "d")));
    Show.p(Keys.ciErase(List.of("Ab", "x"), "AB"));
    Show.p(Keys.ciLookup(List.of("Ab", "x"), "AB"));
    Show.p(Keys.ciIdx(List.of("Ab", "x"), "AB"));
  }
}
