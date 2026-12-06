// Lists and maps at the boundary with host code (audit/java H1, H2, H3, P2):
// a value leanto returns or stores never changes when the host later changes
// a list or map it passed in, and host code cannot change a list leanto
// built. Expected values are the generated code's own results on immutable
// copies of the same input (the Lean values), computed before the host's
// change.
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;

import examples.ORSet;
import examples.Paxos;
import fixtures.ArrayLoops;
import fixtures.Collections;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedList;
import java.util.List;
import java.util.Map;
import leanto.rt.Pair;
import leanto.rt.Rt;
import leanto.rt.Unit;
import org.junit.jupiter.api.Test;

class HostBoundaryTest {
  private static List<BigInteger> nats(int... xs) {
    List<BigInteger> out = new ArrayList<>();
    for (int x : xs) out.add(BigInteger.valueOf(x));
    return out;
  }

  @Test
  void aResultIsNotAViewOfTheHostsList() {
    // H1: `xs.extract 1 3` was a subList view of the host's list
    List<BigInteger> host = nats(1, 2, 3, 4, 5);
    List<BigInteger> slice = Collections.slice(host, BigInteger.ONE, BigInteger.valueOf(3));
    List<BigInteger> expected = Collections.slice(List.copyOf(host), BigInteger.ONE, BigInteger.valueOf(3));
    host.add(0, BigInteger.TEN);
    host.set(2, BigInteger.TEN);
    assertEquals(expected, slice);
  }

  @Test
  void aListStoredByAFunctionKeepsItsValue() {
    // H2: `Node.init id peers` stores `peers`
    List<BigInteger> peers = nats(0, 2);
    Paxos.Node n = Paxos.Node_init(BigInteger.ONE, peers);
    Paxos.Node expected = Paxos.Node_init(BigInteger.ONE, List.copyOf(peers));
    peers.set(0, BigInteger.valueOf(7));
    peers.add(BigInteger.valueOf(8));
    assertEquals(expected, n);
    assertEquals(expected.hashCode(), n.hashCode());
  }

  @Test
  void aRecordKeepsTheValuesOfItsComponents() {
    // H2: records copy a host list or map in their constructor
    HashMap<Pair<String, ORSet.Tag>, Unit> adds = new HashMap<>();
    adds.put(new Pair<>("x", new ORSet.Tag(BigInteger.ONE, BigInteger.ONE)), Unit.UNIT);
    ORSet.State s = new ORSet.State(adds, Map.of());
    ORSet.State expected = new ORSet.State(Map.copyOf(adds), Map.of());
    adds.clear();
    assertEquals(expected, s);
    assertEquals(true, ORSet.State_contains(s, "x"));
    // a list of lists: the inner host lists are copied too
    List<BigInteger> inner = nats(1);
    List<List<BigInteger>> outer = new ArrayList<>(List.of(inner));
    List<List<BigInteger>> kept = Rt.inList(outer, xs -> Rt.inList(xs, "inner"), "outer");
    inner.add(BigInteger.TWO);
    outer.clear();
    assertEquals(List.of(List.of(BigInteger.ONE)), kept);
  }

  @Test
  void listsLeantoBuildsCannotBeChangedByTheHost() {
    // H3: an array built in place was returned as the ArrayList itself
    List<Pair<BigInteger, BigInteger>> ps = ArrayLoops.pairs(nats(1, 2, 3));
    List<Pair<BigInteger, BigInteger>> copy = List.copyOf(ps);
    assertThrows(UnsupportedOperationException.class, () -> ps.add(ps.getFirst()));
    assertThrows(UnsupportedOperationException.class, () -> ps.set(0, ps.getFirst()));
    assertThrows(UnsupportedOperationException.class, () -> ps.subList(0, 1).set(0, ps.getFirst()));
    assertThrows(UnsupportedOperationException.class, () -> ps.removeIf(p -> true));
    assertEquals(copy, ps);
    List<BigInteger> s = Collections.slice(nats(1, 2, 3), BigInteger.ZERO, BigInteger.TWO);
    assertThrows(UnsupportedOperationException.class, () -> s.set(0, BigInteger.TEN));
  }

  @Test
  void listsLeantoBuiltAndImmutableListsAreNotCopied() {
    List<BigInteger> built = Collections.slice(nats(1, 2, 3), BigInteger.ZERO, BigInteger.TWO);
    assertSame(built, Rt.inList(built));
    List<BigInteger> imm = List.of(BigInteger.ONE);
    assertSame(imm, Rt.inList(imm));
    Paxos.Node n = Paxos.Node_init(BigInteger.ONE, List.of(BigInteger.ZERO));
    assertSame(n.peers(), new Paxos.Node(n.id(), n.peers(), n.promised(), n.accepted(), n.ballot(),
        n.proposal(), n.phase(), n.promises(), n.acks(), n.maxRound(), n.chosen()).peers());
  }

  @Test
  void aLinkedListIsCopiedToARandomAccessList() {
    // P2: index loops over a LinkedList were quadratic
    LinkedList<BigInteger> xs = new LinkedList<>();
    for (int i = 0; i < 40_000; i++) xs.add(BigInteger.valueOf(i));
    assertEquals(ArrayLoops.sumArr(List.copyOf(xs)), ArrayLoops.sumArr(xs));
    assertEquals(true, Rt.inList(xs) instanceof java.util.RandomAccess);
  }
}
