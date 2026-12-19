// Differential fuzz driver (Java): reads TSV cases (fn, args..., wantJSON)
// produced by to_tsv.py from cases_with_want.jsonl; args are decoded
// simple values (decimal strings, raw strings, comma-joined lists).
import java.math.BigInteger;
import java.nio.file.*;
import java.util.*;
import leanto.Rt;
import gen.Billing;

public class Fuzz {
  static Rt.List<BigInteger> list(String[] xs) {
    Rt.List<BigInteger> l = null;
    for (int i = xs.length - 1; i >= 0; i--) l = new Rt.List<>(new BigInteger(xs[i]), l);
    return l;
  }
  static String encList(Rt.List<BigInteger> l) {
    StringBuilder sb = new StringBuilder("[");
    for (Rt.List<BigInteger> c = l; c != null; c = c.tail()) {
      if (sb.length() > 1) sb.append(",");
      sb.append('"').append(c.head()).append('"');
    }
    return sb.append("]").toString();
  }
  static BigInteger bi(String s) { return new BigInteger(s); }
  public static void main(String[] args) throws Exception {
    int bad = 0, n = 0;
    for (String line : Files.readAllLines(Path.of(args[0]))) {
      if (line.isBlank()) continue;
      String[] f = line.split("\t", -1);
      String fn = f[0];
      String want = f[f.length - 1];
      String got;
      switch (fn) {
        case "basisPoints" -> got = "\"" + small.fixtures.Pricing.basisPoints(bi(f[1]), bi(f[2])) + "\"";
        case "allocate" -> got = encList(small.fixtures.Pricing.allocate(bi(f[1]), list(f[2].isEmpty() ? new String[0] : f[2].split(","))));
        case "instalments" -> got = encList(small.fixtures.Pricing.instalments(bi(f[1]), bi(f[2])));
        case "isLeap" -> got = Boolean.toString(Billing.isLeap(bi(f[1])));
        case "daysInMonth" -> got = "\"" + Billing.daysInMonth(bi(f[1]), bi(f[2])) + "\"";
        case "parseDigits" -> { var v = Billing.parseDigits(f[1]); got = v == null ? "null" : "\"" + v + "\""; }
        default -> { got = null; }
      }
      n++;
      if (!got.equals(want)) {
        bad++;
        if (bad <= 5) System.out.println("DIFF " + fn + " got " + got + " Lean " + want);
      }
    }
    System.out.printf("fuzz-java: %d of %d agree with Lean%n", n - bad, n);
    if (bad > 0) System.exit(1);
  }
}
