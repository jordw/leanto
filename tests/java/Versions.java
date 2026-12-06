// The memory case of `bin/test --perf` (tests/perf/versions.py): a host keeps
// version 0 of a 10-key map and applies 400,000 updates to the newest. Prints
// `updates<TAB>bytes live` (the heap after GCs) after 0, 100,000 and 400,000
// updates, with version 0 and the newest alive. A program, not a JUnit test.
import java.lang.management.ManagementFactory;
import java.util.Map;
import leanto.rt.Rt;

final class Versions {
  private Versions() {}

  static Map<Long, Long> bump(Map<Long, Long> m, long k) {
    return Rt.mapInsert(m, k, Rt.mapGetD(m, k, 0L) + 1);
  }

  static long live() {
    var mem = ManagementFactory.getMemoryMXBean();
    for (int i = 0; i < 3; i++) mem.gc();
    return mem.getHeapMemoryUsage().getUsed();
  }

  public static void main(String[] args) {
    Map<Long, Long> kept = Rt.mapEmpty();
    for (long k = 0; k < 10; k++) kept = bump(kept, k);
    var m = kept;
    int done = 0;
    for (int n : new int[] {0, 100_000, 400_000}) {
      for (int i = done; i < n; i++) m = bump(m, i % 10);
      done = n;
      System.out.println(n + "\t" + live());
    }
    for (long k = 0; k < 10; k++) if (kept.get(k) != 1L) throw new AssertionError("kept version changed");
    if (m.get(3L) != 40_001L) throw new AssertionError("newest version wrong");
  }
}
