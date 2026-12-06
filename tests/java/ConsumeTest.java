// Consuming entry points (`stepConsume`, Leanto/Own.lean "The boundary with
// host code"; samples/Java FRICTION #5: per-request stepping was quadratic):
// host code drives a state machine one event at a time,
// `s = HostStep.stepConsume(s, e)`, and the state's lists are updated in
// place. Every final state must be Lean's (tests/vectors/HostStep.lean and
// HostStepDup.lean), every list a call hands out must stay as Lean says
// while later consuming calls run, and a plain call must leave its argument
// as it was. Host lists that cannot change (List.of) are copied, not
// changed, at their first update.
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import fixtures.HostStep;
import fixtures.HostStepDup;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import leanto.rt.Pair;
import org.junit.jupiter.api.Test;

class ConsumeTest {
  @SuppressWarnings("unchecked")
  static List<Map<String, Object>> vectors(String name) throws IOException {
    return (List<Map<String, Object>>) Json.parse(Files.readString(Path.of("tests/vectors/" + name + ".json")));
  }

  static HostStep.Log init() {
    return new HostStep.Log(List.of(), T.n(0));
  }

  static List<String> nats(List<BigInteger> xs) {
    return xs.stream().map(BigInteger::toString).toList();
  }

  static Map<String, Object> logJ(HostStep.Log s) {
    Map<String, Object> m = new LinkedHashMap<>();
    m.put("log", nats(s.log()));
    m.put("count", s.count().toString());
    return m;
  }

  static Map<String, Object> twoJ(HostStepDup.Two t) {
    Map<String, Object> m = new LinkedHashMap<>();
    m.put("a", nats(t.a()));
    m.put("b", nats(t.b()));
    return m;
  }

  @SuppressWarnings("unchecked")
  static List<BigInteger> events(Map<String, Object> c) {
    return ((List<String>) c.get("events")).stream().map(BigInteger::new).toList();
  }

  @Test
  @SuppressWarnings("unchecked")
  void consumingEntryPointsGiveLeansStates() throws IOException {
    for (var c : vectors("hoststep")) {
      HostStep.Log s = init(), t = init(), r = init();
      List<BigInteger> xs = List.of();
      HostStep.Outer o = new HostStep.Outer(init(), "o", List.of());
      List<BigInteger> outs = new ArrayList<>();
      for (BigInteger e : events(c)) {
        s = HostStep.stepConsume(s, e);
        Pair<HostStep.Log, BigInteger> p = HostStep.stepOutConsume(t, e);
        t = p.fst();
        outs.add(p.snd());
        r = HostStep.stepResetConsume(r, e);
        xs = HostStep.pushEventConsume(xs, e);
        o = HostStep.stepOuterConsume(o, e);
      }
      Object at = c.get("events");
      assertEquals(c.get("step"), logJ(s), at.toString());
      assertEquals(c.get("stepOut"), logJ(t), at.toString());
      assertEquals(c.get("outs"), nats(outs), at.toString());
      assertEquals(c.get("stepReset"), logJ(r), at.toString());
      assertEquals(c.get("pushEvent"), nats(xs), at.toString());
      Map<String, Object> outer = new LinkedHashMap<>();
      outer.put("inner", logJ(o.inner()));
      outer.put("name", o.name());
      outer.put("seen", nats(o.seen()));
      assertEquals(c.get("stepOuter"), outer, at.toString());
      assertEquals(c.get("total"), HostStep.total(s).toString(), at.toString());
    }
  }

  @Test
  void plainFunctionsLeaveTheirArgumentsAsTheyWere() throws IOException {
    for (var c : vectors("hoststep")) {
      HostStep.Log s = init();
      List<HostStep.Log> kept = new ArrayList<>();
      List<Map<String, Object>> keptJ = new ArrayList<>();
      for (BigInteger e : events(c)) {
        kept.add(s);
        keptJ.add(logJ(s));
        s = HostStep.step(s, e);
      }
      assertEquals(c.get("step"), logJ(s));
      for (int i = 0; i < kept.size(); i++) assertEquals(keptJ.get(i), logJ(kept.get(i)));
    }
  }

  @Test
  void hostListsAreCopiedAtTheirFirstUpdateNotChanged() {
    List<BigInteger> mine = List.of(T.n(1), T.n(2));
    HostStep.Log s = HostStep.stepConsume(new HostStep.Log(mine, T.n(2)), T.n(3));
    assertEquals(T.ns(1, 2), mine);
    assertEquals(T.ns(1, 2, 3), s.log());
    List<BigInteger> fixed = Arrays.asList(T.n(1), T.n(2));
    assertEquals(T.ns(1, 2, 5), HostStep.pushEventConsume(fixed, T.n(5)));
    assertEquals(T.ns(1, 2), fixed);
  }

  @Test
  void aConstantListPutInAStateIsCopied() throws IOException {
    Object lean = vectors("hoststep").stream()
        .filter(c -> c.get("events").equals(List.of("0"))).findFirst().orElseThrow().get("stepReset");
    HostStep.Log r = HostStep.stepResetConsume(init(), T.n(0));
    for (long e : new long[] {1, 2, 3}) r = HostStep.stepResetConsume(r, T.n(e));
    assertEquals(lean, logJ(HostStep.stepReset(init(), T.n(0))));
    assertEquals(lean, logJ(HostStep.stepResetConsume(init(), T.n(0))));
  }

  @Test
  void onlyFunctionsThatUpdateInPlaceGetOne() {
    assertTrue(Arrays.stream(HostStep.class.getMethods()).anyMatch(m -> m.getName().equals("stepConsume")));
    assertTrue(Arrays.stream(HostStep.class.getMethods()).noneMatch(m -> m.getName().equals("totalConsume")));
    // these update a list the result holds too: nothing to consume
    assertTrue(Arrays.stream(HostStepDup.class.getMethods())
        .noneMatch(m -> m.getName().equals("stepKeepConsume") || m.getName().equals("shiftConsume")));
  }

  @Test
  @SuppressWarnings("unchecked")
  void listsAConsumingCallHandsOutAreTheHostsOwn() throws IOException {
    for (var c : vectors("hoststepdup")) {
      HostStep.Log d = init(), k = init(), p = init(), cs = init();
      // the host's own `t`, which `carryConsume` does not consume: an
      // ArrayList, which a consuming function would update in place
      HostStep.Log held = new HostStep.Log(new ArrayList<>(T.ns(1, 2)), T.n(2));
      HostStepDup.Two tw = new HostStepDup.Two(List.of(), List.of());
      HostStepDup.Two sh = new HostStepDup.Two(List.of(), List.of());
      List<List<String>> dups = new ArrayList<>(), keeps = new ArrayList<>();
      List<List<BigInteger>> dupsHeld = new ArrayList<>(), keepsHeld = new ArrayList<>();
      List<HostStep.Log> pairs = new ArrayList<>();
      for (BigInteger e : events(c)) {
        var dr = HostStepDup.stepDupConsume(d, e);
        d = dr.fst();
        dupsHeld.add(dr.snd());
        var kr = HostStepDup.stepKeep(k, e);
        k = kr.fst();
        keepsHeld.add(kr.snd());
        var pr = HostStepDup.pairConsume(p, e);
        p = pr.fst();
        pairs.add(pr.snd());
        tw = HostStepDup.twinConsume(tw, e);
        sh = HostStepDup.shift(sh, e);
        // what a consuming function returns may be consumed in turn
        var cr = HostStepDup.carryConsume(cs, held, e);
        cs = cr.fst();
        assertEquals(c.get("carried"), logJ(HostStep.stepResetConsume(cr.snd(), T.n(9))));
      }
      assertEquals(c.get("held"), logJ(held));
      assertEquals(c.get("carry"), logJ(cs));
      for (var x : dupsHeld) dups.add(nats(x));
      for (var x : keepsHeld) keeps.add(nats(x));
      String at = c.get("events").toString();
      assertEquals(c.get("stepDup"), logJ(d), at);
      assertEquals(c.get("dups"), dups, at);
      assertEquals(c.get("stepKeep"), logJ(k), at);
      assertEquals(c.get("keeps"), keeps, at);
      assertEquals(c.get("pair"), logJ(p), at);
      assertEquals(c.get("pairs"), pairs.stream().map(ConsumeTest::logJ).toList(), at);
      assertEquals(c.get("twin"), twoJ(tw), at);
      assertEquals(c.get("shift"), twoJ(sh), at);
    }
  }

  @Test
  void aListLeantoBuiltCannotBeChangedByTheHost() {
    HostStep.Log s = HostStep.stepConsume(init(), T.n(1));
    assertThrows(UnsupportedOperationException.class, () -> s.log().add(T.n(2)));
  }
}
