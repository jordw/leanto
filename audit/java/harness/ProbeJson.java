import java.math.BigInteger;
import java.util.List;
import java.util.function.Supplier;
import leanto.rt.Codecs;
import leanto.rt.DecodeError;
import probe.Host;

/** Hostile JSON given to the generated codecs (audit/java/REPORT.md, J*). */
public class ProbeJson {
  static void run(String what, Supplier<Object> f) {
    long t0 = System.nanoTime();
    String r;
    try {
      Object v = f.get();
      String s = String.valueOf(v);
      r = "ok: " + (s.length() > 60 ? s.substring(0, 60) + "…" : s);
    } catch (DecodeError e) {
      r = "DecodeError " + e.getMessage();
    } catch (Throwable e) {
      r = "THROWS " + e.getClass().getName();
    }
    System.out.println(what + " -> " + r + " (" + (System.nanoTime() - t0) / 1_000_000 + " ms)");
  }

  public static void main(String[] a) {
    // J1: nesting
    for (int n : new int[] {1000, 10000, 100000}) {
      String deep = "[".repeat(n) + "]".repeat(n);
      run("J1 list(NAT).decode of " + n + " nested arrays", () -> Codecs.list(Codecs.NAT).decode(deep));
      String deepObj = "{\"a\":".repeat(n) + "1" + "}".repeat(n);
      run("J1 Sorted.fromJson of " + n + " nested objects", () -> Host.Sorted.fromJson(deepObj));
    }
    // J2: a lone surrogate in the text itself (not as an escape)
    run("J2 STRING.decode(\"\\\"a\\uD800b\\\"\") (an escaped lone surrogate)", () -> Codecs.STRING.decode("\"a\\uD800b\""));
    run("J2 STRING.decode(\"a<U+D800 itself>b\")", () -> Codecs.STRING.decode("\"a\uD800b\""));
    run("J2 CHAR.decode(\"<U+DC00 itself>\")", () -> Codecs.CHAR.decode("\"\uDC00\""));
    run("J2 Sorted.fromJson with key \"x<U+D800 itself>s\"", () -> Host.Sorted.fromJson("{\"xs\":[],\"x\uD800s\":1}"));
    // J3: big numbers
    for (int d : new int[] {10000, 100000, 1000000}) {
      String digits = "\"" + "7".repeat(d) + "\"";
      run("J3 NAT.decode of " + d + " digits", () -> Codecs.NAT.decode(digits).bitLength());
      BigInteger big = new BigInteger("7".repeat(d));
      run("J3 NAT.encode of " + d + " digits", () -> Codecs.NAT.encode(big).length());
    }
    // J4: duplicate object members (last wins, as JSON.parse) and map keys
    run("J4 Sorted.fromJson({\"xs\":[\"1\"],\"xs\":[\"2\"]})", () -> Host.Sorted.fromJson("{\"xs\":[\"1\"],\"xs\":[\"2\"]}"));
    run("J4 map(NAT,NAT).decode([[\"1\",\"2\"],[\"1\",\"3\"]])",
        () -> Codecs.map(Codecs.NAT, Codecs.NAT).decode("[[\"1\",\"2\"],[\"1\",\"3\"]]"));
    // J5: decoded maps and lists are unmodifiable
    run("J5 list(NAT).decode(...).add", () -> Codecs.list(Codecs.NAT).decode("[\"1\"]").add(BigInteger.TWO));
    // J6: numbers where a Nat53 is expected
    run("J6 NAT53.decode(\"9007199254740990.6\")", () -> Codecs.NAT53.decode("9007199254740990.6"));
    run("J6 NAT53.decode(\"-0\")", () -> Codecs.NAT53.decode("-0"));
    run("J6 NAT53.decode(\"4e0\")", () -> Codecs.NAT53.decode("4e0"));
    // J7: a huge number literal where a Nat is expected (the error message parses it as a double)
    run("J7 NAT.decode(<1e6-digit JSON number>)", () -> Codecs.NAT.decode("9".repeat(1000000)));
  }
}
