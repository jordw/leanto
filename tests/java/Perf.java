// The scaling benchmarks (Fixtures/Perf.lean) timed in Java for
// `bin/test --perf` (port of tests/ts/perf.ts): prints
// `bench<TAB>n<TAB>seconds per call` for every size in tests/perf/benches.tsv.
// A program, not a JUnit test.
import fixtures.Cases;
import fixtures.HostStep;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.math.BigInteger;
import java.util.Arrays;
import java.util.List;

final class Perf {
  private Perf() {}

  /**
   * `perf.hostStep`: a state machine fed one event per call through its consuming entry point
   * (Lean's `perf.hostStep` is the same loop inside Lean).
   */
  static long hostStep(int n) {
    HostStep.Log s = new HostStep.Log(List.of(), BigInteger.ZERO);
    for (int i = 1; i <= n; i++) s = HostStep.stepConsume(s, BigInteger.valueOf(i));
    return s.log().size() + s.count().longValue();
  }

  /** Seconds per call: calls repeated for at least 20 ms. */
  static double sample(String w, int n) {
    long start = System.nanoTime();
    long now = start;
    int k = 0;
    long sink = 0;
    while (k == 0 || now - start < 20_000_000L) {
      sink += w.equals("hostStep") ? hostStep(n) : Cases.run("perf." + w, Integer.toString(n)).length();
      k++;
      now = System.nanoTime();
    }
    if (sink == 0) System.err.println(w + ": empty result");
    return (now - start) / 1e9 / k;
  }

  static double median3(String w, int n) {
    double[] xs = {sample(w, n), sample(w, n), sample(w, n)};
    Arrays.sort(xs);
    return xs[1];
  }

  public static void main(String[] args) throws IOException {
    Path path = Path.of(args.length > 0 ? args[0] : "tests/perf/benches.tsv");
    for (String line : Files.readAllLines(path)) {
      if (line.startsWith("#") || line.isBlank()) continue;
      String[] fields = line.split("\t");
      int[] ns = Arrays.stream(fields[1].trim().split(" ")).mapToInt(Integer::parseInt).toArray();
      // warm up (the JIT) for 0.3 s at the smallest size
      for (long t0 = System.nanoTime(); System.nanoTime() - t0 < 300_000_000L; ) sample(fields[0], ns[0]);
      for (int n : ns) {
        double t = median3(fields[0], n);
        System.out.println(fields[0] + "\t" + n + "\t" + t);
        if (t > 2) break;
      }
    }
  }
}
