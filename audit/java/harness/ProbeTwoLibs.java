import java.math.BigInteger;
import java.util.List;

/** Two libraries generated separately (`leanto gen Probe.Host`, `leanto gen Probe.Fuzz`),
 * both on the classpath: each ships its own `lean.Lean` and `leanto.rt` (audit/java/REPORT.md, K1). */
public class ProbeTwoLibs {
  public static void main(String[] a) {
    System.out.println("Host.sortedOk = " + probe.Host.sortedOk(List.of(BigInteger.ONE, BigInteger.TWO)));
    System.out.println("Fuzz.strOps = " + probe.Fuzz.strOps(BigInteger.valueOf(4)).size());
  }
}
