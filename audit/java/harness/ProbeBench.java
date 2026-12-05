import java.math.BigInteger;
import java.util.ArrayList;
import java.util.LinkedList;
import java.util.List;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.function.Supplier;
import probe.Bench;

/** The microbenchmarks of Probe/BenchMain.lean, in generated Java (audit/java/REPORT.md, P*). */
public class ProbeBench {
  static void time(String what, Supplier<Object> f) {
    long t0 = System.nanoTime();
    Object r = f.get();
    System.out.println(what + " = " + r + ": " + (System.nanoTime() - t0) / 1_000_000 + " ms");
  }

  static String text(int m, int salt) {
    StringBuilder b = new StringBuilder();
    for (int i = 0; i < m; i++) b.appendCodePoint(i % 3 == 0 ? '0' + (salt % 10) : i % 3 == 1 ? 'é' : '€');
    return b.toString();
  }

  public static void main(String[] a) throws Exception {
    int n = a.length > 0 ? Integer.parseInt(a[0]) : 1000000;
    int m = n / 5;
    for (int round = 0; round < 3; round++) {
      time("collatz " + n, () -> Bench.collatz(BigInteger.valueOf(n)));
      time("collatz64 " + n, () -> Long.toUnsignedString(Bench.collatz64(BigInteger.valueOf(n))));
      String s = text(m, 7);
      time("digits (" + m + " chars)", () -> Bench.digits(s));
      List<BigInteger> xs = new ArrayList<>();
      for (int i = 0; i < m; i++) xs.add(BigInteger.valueOf(i));
      time("sumIdx (" + m + ")", () -> Bench.sumIdx(xs));
      time("sumRec (" + m + ")", () -> Bench.sumRec(xs));
    }
    // P2: a LinkedList from host code
    for (int k : new int[] {5000, 10000, 20000, 40000}) {
      List<BigInteger> ys = new LinkedList<>();
      for (int i = 0; i < k; i++) ys.add(BigInteger.valueOf(i));
      time("sumIdx (LinkedList of " + k + ")", () -> Bench.sumIdx(ys));
      time("sumRec (LinkedList of " + k + ")", () -> Bench.sumRec(ys));
    }
    // P3: string positions on several threads, each walking its own non-ASCII string
    for (int threads : new int[] {1, 4, 8}) {
      int len = 20000;
      ExecutorService pool = Executors.newFixedThreadPool(threads);
      List<String> texts = new ArrayList<>();
      for (int t = 0; t < threads; t++) texts.add(text(len, t));
      long t0 = System.nanoTime();
      List<Future<BigInteger>> fs = new ArrayList<>();
      for (String t : texts) fs.add(pool.submit(() -> Bench.digits(t)));
      for (Future<BigInteger> f : fs) f.get();
      System.out.println("digits on " + threads + " threads, each its own " + len + "-char string: "
          + (System.nanoTime() - t0) / 1_000_000 + " ms");
      pool.shutdown();
    }
  }
}
