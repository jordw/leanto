import java.math.BigInteger;
import java.util.ArrayList;
import java.util.LinkedList;
import java.util.List;
import probe.Host;

/** What host code can do to generated values (audit/java/REPORT.md, H*). */
public class ProbeHost {
  static BigInteger n(long x) {
    return BigInteger.valueOf(x);
  }

  public static void main(String[] a) {
    // H1: a result that is a view of the host's list
    List<BigInteger> mine = new ArrayList<>(List.of(n(1), n(2), n(3), n(4)));
    List<BigInteger> three = Host.firstThree(mine);
    System.out.println("H1 firstThree = " + three);
    mine.add(0, n(99));
    try {
      System.out.println("H1 after the host inserts into its own list: firstThree = " + three);
    } catch (RuntimeException e) {
      System.out.println("H1 after the host inserts into its own list: reading firstThree throws " + e);
    }
    // H2: an invariant checked by a smart constructor, broken afterwards
    List<BigInteger> xs = new ArrayList<>(List.of(n(1), n(2), n(3)));
    Host.Sorted s = Host.mkSorted(xs).orElseThrow();
    xs.set(0, n(50));
    System.out.println("H2 sortedOk(s.xs()) = " + Host.sortedOk(s.xs()) + ", sMin(s) = " + Host.sMin(s));
    // H3: a returned list that is modifiable
    List<BigInteger> b = Host.build(n(3));
    try {
      b.add(n(7));
      System.out.println("H3 build(3).add(7) succeeded: " + b + " (" + b.getClass().getName() + ")");
    } catch (UnsupportedOperationException e) {
      System.out.println("H3 build(3) is unmodifiable");
    }
    List<BigInteger> r = Host.buildRev(n(3));
    try {
      r.add(n(7));
      System.out.println("H3 buildRev(3).add(7) succeeded: " + r);
    } catch (UnsupportedOperationException e) {
      System.out.println("H3 buildRev(3) is unmodifiable");
    }
    // H4: values outside the Lean type
    System.out.println("H4 natFact(-1) = " + Host.natFact(n(-1)) + " (true for every Nat in Lean)");
    System.out.println("H4 u8Fact(300) = " + Host.u8Fact(300) + " (true for every UInt8 in Lean)");
    System.out.println("H4 charFact(0xD800) = " + Host.charFact(0xD800) + " (true for every Char in Lean)");
    System.out.println("H4 finFact(new Fin3(7)) = " + Host.finFact(new Host.Fin3(n(7))) + " (true for every Fin 3 in Lean)");
    // H5: JSON decoders do not check Fin bounds, Vector sizes or proof fields
    for (String j : new String[] {"{\"cells\":[\"10\",\"20\",\"30\"],\"cursor\":\"2\"}",
        "{\"cells\":[\"10\",\"20\",\"30\"],\"cursor\":\"7\"}", "{\"cells\":[\"10\"],\"cursor\":\"2\"}"}) {
      try {
        Host.Table t = Host.Table.fromJson(j);
        System.out.println("H5 Table.fromJson(" + j + ") = " + t + "; atCursor = " + Host.atCursor(t));
      } catch (RuntimeException e) {
        System.out.println("H5 Table.fromJson(" + j + ") decoded, then atCursor threw " + e);
      }
    }
    Host.Pos p = Host.Pos.fromJson("{\"n\":\"0\"}");
    System.out.println("H5 Pos.fromJson({\"n\":\"0\"}) = " + p + "; posFact = " + Host.posFact(p) + " (true for every Pos in Lean)");
    System.out.println("H4 Fin3 decodes {\"i\":\"7\"}: " + Host.Fin3.fromJson("{\"i\":\"7\"}"));
  }
}
