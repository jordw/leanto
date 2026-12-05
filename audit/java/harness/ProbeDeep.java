import java.math.BigInteger;
import java.util.function.Supplier;
import probe.Deep;

/** Recursion depth of generated code (audit/java/REPORT.md, D*). Lean computes
 * every one of these at n = 100000 (Probe/Deep.lean's #evals). */
public class ProbeDeep {
  static void run(String what, Supplier<Object> f) {
    try {
      System.out.println(what + " = " + Show.show(f.get()));
    } catch (StackOverflowError e) {
      System.out.println(what + ": StackOverflowError");
    } catch (RuntimeException e) {
      System.out.println(what + ": " + e);
    }
  }

  public static void main(String[] a) {
    for (int n : new int[] {1000, 3000, 10000, 30000, 100000}) {
      BigInteger b = BigInteger.valueOf(n);
      System.out.println("-- n = " + n);
      run("spineSize (tree recursion)", () -> Deep.spineSize(b));
      run("spineEq (derived BEq)", () -> Deep.spineEq(b));
      run("isEven (mutual recursion)", () -> Deep.isEven(b));
      run("chain len (linear recursion, a loop)", () -> Deep.Chain_len(Deep.chain(b)));
      run("rose depth (through foldl)", () -> Deep.Rose_depth(Deep.roseChain(b)));
      run("Chain.toJson", () -> Deep.chain(b).toJson().length());
      String json = "{\"tag\":\"link\",\"next\":".repeat(n) + "{\"tag\":\"stop\"}" + "}".repeat(n);
      run("Chain.fromJson", () -> Deep.Chain_len(Deep.Chain.fromJson(json)));
      run("record hashCode", () -> Deep.spine(b).hashCode() != 0);
      run("record equals", () -> Deep.spine(b).equals(Deep.spine(b)));
      run("record toString", () -> Deep.chain(b).toString().length());
    }
  }
}
