import java.math.BigInteger;
import probe.Keywords;

public class ProbeKeywords {
  static BigInteger n(long x) {
    return BigInteger.valueOf(x);
  }

  public static void main(String[] a) {
    Keywords.Rec r = new Keywords.Rec(n(1), "ab", true, n(2), n(3), n(4), n(5), n(6), n(7), n(8), n(9), n(10), n(11));
    Show.p(Keywords.total(r));
    Show.p(Keywords.kindName(Keywords.Kind.null_));
    Show.p(Keywords.nodeSize(new Keywords.Node.Record(r)));
    Show.p(Keywords.new_(n(1), n(2)));
    // a field named toJson: the accessor replaces the toJson() method (by design)
  }
}
