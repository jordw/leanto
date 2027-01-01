import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;
import java.util.Random;
import leanto.Rt;
import tests.fixtures.machine.HeldMaps;

/** See held-maps.sh. */
class HeldMapsCheck {
  static final BigInteger ONE = BigInteger.ONE, LESS = BigInteger.valueOf(-1);

  static boolean refused(Runnable f) {
    try {
      f.run();
      return false;
    } catch (IllegalArgumentException e) {
      return true;
    }
  }

  static void must(boolean ok, String what) {
    if (!ok) throw new AssertionError(what);
  }

  static Rt.Map<String, BigInteger> n(BigInteger size, String key, BigInteger val, Rt.Map<String, BigInteger> l, Rt.Map<String, BigInteger> r) {
    return new Rt.Map<>(size, key, val, l, r);
  }

  public static void main(String[] args) {
    // a value that isn't of its type: at the top, below, a key, a size; the second time too
    for (var bad : List.of(n(ONE, "a", LESS, null, null), n(ONE, "b", ONE, n(ONE, "a", null, null, null), null), n(ONE, null, ONE, null, null), n(LESS, "a", ONE, null, null), n(ONE, "\ud800", ONE, null, null)))
      for (int i = 0; i < 2; i++)
        must(refused(() -> HeldMaps.find(bad, "a")) && refused(() -> HeldMaps.total(new HeldMaps.Box(bad))) && refused(() -> HeldMaps.put(new HeldMaps.Box(bad), "a", ONE)), "" + bad);
    var good = HeldMaps.put(new HeldMaps.Box(null), "a", ONE).counts();
    must(!refused(() -> HeldMaps.find(good, "a")) && !refused(() -> HeldMaps.total(new HeldMaps.Box(good))), "a right one");
    must(good.equals(n(good.size(), "a", ONE, null, null)) && good.hashCode() == n(good.size(), "a", ONE, null, null).hashCode() && good.toString().startsWith("Map[size="), "what a map is");
    must(refused(() -> HeldMaps.has(new Rt.Set<>(new Rt.Map<>(ONE, "a", null, null, null)), "a")) && !refused(() -> HeldMaps.has(new Rt.Set<>(new Rt.Map<>(ONE, "a", true, null, null)), "a")), "a set");
    must(!refused(() -> HeldMaps.deep(null)) && !refused(() -> HeldMaps.deep(new Rt.Some<>(null))) && !refused(() -> HeldMaps.deep(new Rt.Some<>(ONE))), "options");
    must(refused(() -> HeldMaps.picks(new Rt.Map<>(ONE, null, null, null, null))) && !refused(() -> HeldMaps.picks(new Rt.Map<>(ONE, "a", null, null, null))), "the keys of a map of options");
    must(refused(() -> HeldMaps.deep(new Rt.Some<>(LESS))), "a wrong option");

    var r = new Random(1);
    var passing = new ArrayList<Rt.Map<String, BigInteger>>();
    var failing = new ArrayList<Rt.Map<String, BigInteger>>();
    passing.add(null);
    for (int i = 0; i < 20000; i++) {
      boolean fails = r.nextInt(100) < 3;
      var val = fails ? LESS : ONE;
      var kids = new ArrayList<Rt.Map<String, BigInteger>>();
      // (a map no more than 7 deep, which `size` says here: an error shows the whole)
      int deep = 0;
      for (int k = 0; k < 2; k++) {
        var from = !failing.isEmpty() && r.nextInt(100) < 5 ? failing : passing;
        var kid = from.get(from.size() - 1 - r.nextInt(Math.min(from.size(), 30)));
        if (kid != null && kid.size().intValue() > 6) kid = null;
        fails |= kid != null && from == failing;
        kids.add(kid);
        if (kid != null) deep = Math.max(deep, kid.size().intValue());
      }
      (fails ? failing : passing).add(n(BigInteger.valueOf(deep + 1), "" + i, val, kids.get(0), kids.get(1)));
      for (var from : List.of(passing, failing)) {
        if (from.isEmpty()) continue;
        var m = from.get(r.nextInt(2) == 0 ? from.size() - 1 : r.nextInt(from.size()));
        must(refused(() -> HeldMaps.find(m, "a")) == (from == failing), "map " + i);
      }
    }
    System.out.println("Java refuses what isn't of its type in a map");
  }
}
