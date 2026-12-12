// JSON codecs (docs/design.md §3.5; port of tests/ts/codec.test.ts) against
// Lean's own encoding: every case of tests/vectors/codecs.json (from
// tests/vectors/Codecs.lean, written by `Leanto.EncodeJson`) is computed again
// here from its kind and args; the generated codec must decode Lean's JSON to
// that value, and encode the value to Lean's JSON text exactly. Then round
// trips over random values, and decoders' errors on malformed input.
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import examples.Cart;
import examples.ORSet;
import examples.Paxos;
import examples.Raft;
import examples.Semver;
import fixtures.Bounded;
import fixtures.Classes;
import fixtures.GenericOption;
import fixtures.JsonNames;
import fixtures.Lib;
import fixtures.NestedOption;
import fixtures.Regress;
import fixtures.Semantics;
import fixtures.Spike;
import fixtures.Trees;
import lean.Lean;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.TreeSet;
import java.util.function.BiConsumer;
import java.util.function.Function;
import java.util.function.Supplier;
import leanto.rt.Codec;
import leanto.rt.Codecs;
import leanto.rt.DecodeError;
import leanto.rt.JsonValue;
import leanto.rt.Pair;
import leanto.rt.Result;
import leanto.rt.Rt;
import leanto.rt.Unit;
import org.junit.jupiter.api.Test;

class CodecTest {
  /** A check of one vector: decode Lean's text to the expected value, encode that value to it. */
  private static <T> BiConsumer<String, String> c(Codec<T> codec, T value) {
    return (json, label) -> {
      T back = codec.decode(json);
      assertEquals(value, back, label + ": decode(Lean's JSON) differs");
      assertEquals(json, codec.encode(value), label + ": encode differs");
      assertEquals(json, codec.encode(back), label + ": encode ∘ decode differs");
    };
  }

  private static BigInteger n(long v) {
    return BigInteger.valueOf(v);
  }

  private static BigInteger big(String s) {
    return new BigInteger(s);
  }

  private static Paxos.Config paxosCfg(int i) {
    long[][] cs = {{3, 0, 2}, {5, 10, 5}, {7, 30, 10}};
    return new Paxos.Config(n(cs[i][0]), n(cs[i][1]), n(cs[i][2]));
  }

  private static Raft.Config raftCfg(int i) {
    return i == 0
        ? new Raft.Config(n(3), n(3), n(10), n(8), n(0), n(0), n(0), n(0))
        : new Raft.Config(n(5), n(3), n(8), n(5), n(1), n(1), n(10), n(5));
  }

  private static final List<ORSet.Op> ORSET_OPS = List.of(
      new ORSet.Op.Add(n(0), "a"), new ORSet.Op.Add(n(1), "b"), new ORSet.Op.Add(n(0), "𝄞"),
      new ORSet.Op.Remove(n(0), "a"), new ORSet.Op.Merge(n(1), n(0)), new ORSet.Op.Add(n(2), "é"),
      new ORSet.Op.Merge(n(2), n(1)), new ORSet.Op.Remove(n(2), "b"), new ORSet.Op.Add(n(1), "a"),
      new ORSet.Op.Merge(n(0), n(2)));

  private static Regress.Wide wide() {
    return new Regress.Wide(n(1), n(2), n(3));
  }

  private static <K, V> Map<K, V> mapOf(List<Pair<K, V>> kvs) {
    Map<K, V> m = new HashMap<>();
    for (Pair<K, V> kv : kvs) m.put(kv.fst(), kv.snd());
    return m;
  }

  private static <K> Map<K, Unit> setOf(List<K> ks) {
    Map<K, Unit> m = new HashMap<>();
    for (K k : ks) m.put(k, Unit.UNIT);
    return m;
  }

  /** The check of a vector, from its kind and args. */
  private static BiConsumer<String, String> kase(String kind, List<String> args) {
    Supplier<Codec<Pair<Paxos.Node, List<Paxos.Packet>>>> paxosStep =
        () -> Codecs.prod(Paxos.Node.CODEC, Codecs.list(Paxos.Packet.CODEC));
    Supplier<Codec<Pair<Raft.Node, List<Raft.Packet>>>> raftStep =
        () -> Codecs.prod(Raft.Node.CODEC, Codecs.list(Raft.Packet.CODEC));
    return switch (kind) {
      case "paxos.simulate" -> c(Paxos.Cluster.CODEC, Paxos.simulate(
          paxosCfg(Integer.parseInt(args.get(0))), Long.parseUnsignedLong(args.get(1)), big(args.get(2))));
      case "raft.simulate" -> c(Raft.Cluster.CODEC, Raft.simulate(
          raftCfg(Integer.parseInt(args.get(0))), Long.parseUnsignedLong(args.get(1)), big(args.get(2))));
      case "paxos.step.propose" -> c(paxosStep.get(),
          Paxos.step(Paxos.nodeInit(n(1), List.of(n(0), n(2))), new Paxos.Event.Propose("v\"1\"")));
      case "paxos.step.timeout" -> c(paxosStep.get(),
          Paxos.step(Paxos.nodeInit(n(1), List.of(n(0), n(2))), new Paxos.Event.Timeout()));
      case "raft.step.timeout" -> c(raftStep.get(),
          Raft.step(Raft.nodeInit(n(1), List.of(n(0), n(2))), new Raft.Event.ElectionTimeout()));
      case "raft.step.request" -> c(raftStep.get(),
          Raft.step(Raft.nodeInit(n(1), List.of(n(0), n(2))), new Raft.Event.ClientRequest("set x")));
      case "orset.run" -> c(Codecs.list(ORSet.Replica.CODEC),
          ORSet.run(n(3), ORSET_OPS.subList(0, Integer.parseInt(args.get(0)))));
      case "semver.parse" -> c(Codecs.option(Semver.Version.CODEC), Semver.versionParse(args.get(0)));
      case "cart.items" -> c(Codecs.list(Cart.LineItem.CODEC), List.of(
          new Cart.LineItem("a-1", n(250), n(3)), new Cart.LineItem("", n(0), big("18446744073709551616"))));
      case "cart.tiers" -> c(Codecs.list(Cart.Tier.CODEC), List.of(Cart.Tier.basic, Cart.Tier.silver, Cart.Tier.gold));
      case "spike.pair" -> c(Spike.Pair.codec(Codecs.STRING), Spike.swap(new Spike.Pair<>("x", "y")));
      case "spike.pairNat" -> c(Spike.Pair.codec(Codecs.NAT), Spike.swap(new Spike.Pair<>(n(1), n(2))));
      case "spike.shapes" -> c(Codecs.list(Spike.Shape.CODEC), List.of(
          new Spike.Shape.Circle(n(2)), new Spike.Shape.Rect(n(3), n(4)), new Spike.Shape.Empty()));
      case "spike.posnat" -> c(Spike.PosNat.CODEC, Spike.posNatOne());
      case "regress.odd" -> c(Codecs.list(Regress.Odd.CODEC), Regress.oddSample());
      case "regress.labeled" -> c(Codecs.list(Regress.Labeled.CODEC),
          List.of(Regress.mkItem("t"), new Regress.Labeled.Blank()));
      case "regress.wide" -> c(Codecs.prod(Regress.Narrow.CODEC, Regress.Wide.CODEC),
          new Pair<>(Regress.narrow(Regress.bumpA(wide())), Regress.bumpA(wide())));
      case "regress.pt" -> c(Codecs.list(Regress.Pt.CODEC), List.of(
          new Regress.Pt(n(0), n(-5)), new Regress.Pt(n(7), big("123456789012345678901234567890"))));
      case "regress.widths" -> c(Codecs.prod(Codecs.uint(8), Codecs.uint(64)), Regress.widths(4294967295L));
      case "regress.meters" -> c(Codecs.list(Regress.Meter.CODEC), Regress.meters(big(args.get(0))));
      case "semantics.pt" -> c(Semantics.Pt.CODEC, new Semantics.Pt(n(-1), n(1)));
      case "semantics.enums" -> c(Codecs.prod(Semantics.Suit.CODEC, Codecs.list(Semantics.Color.CODEC)),
          new Pair<>(Semantics.Suit.spades, List.of(Semantics.Color.red, Semantics.Color.blue)));
      case "lib.split" -> c(Codecs.prod(Codecs.list(Lib.Order.CODEC), Codecs.list(Lib.Order.CODEC)),
          Lib.split(List.of(new Lib.Order("o1", n(5), true), new Lib.Order("o\n2", n(0), false))));
      case "classes.money" -> c(Codecs.list(Classes.Money.CODEC),
          List.of(new Classes.Money(n(0)), new Classes.Money(n(12345))));
      case "classes.order" -> c(Codecs.list(Lean.Ordering.CODEC),
          List.of(Classes.order(n(1), n(2)), Classes.order(n(2), n(2)), Classes.order(n(3), n(2))));
      case "builtin.strings" -> c(Codecs.list(Codecs.STRING), List.of(
          "", "\"quoted\" \\ back", "tab\tnl\ncr\rff\fbs\bnul\0us\u001f del\u007f", "é 𝄞 \u2028 \ue000"));
      case "builtin.chars" -> c(Codecs.list(Codecs.CHAR),
          List.of((int) 'a', (int) '"', 0, (int) 'é', 0x1D11E, 0xFFFF));
      case "builtin.except" -> c(Codecs.list(Codecs.except(Codecs.STRING, Codecs.NAT)),
          List.of(new Result.Ok<>(n(3)), new Result.Err<>("bad")));
      case "builtin.optionUnit" -> c(Codecs.list(Codecs.option(Codecs.UNIT)),
          List.of(Optional.empty(), Optional.of(Unit.UNIT)));
      case "builtin.options" -> c(Codecs.list(Codecs.option(Codecs.NAT)), List.of(Optional.empty(), Optional.of(n(0))));
      case "builtin.uints" -> c(
          Codecs.prod(Codecs.uint(8), Codecs.prod(Codecs.uint(16), Codecs.prod(Codecs.uint(32), Codecs.uint(64)))),
          new Pair<>(255L, new Pair<>(65535L, new Pair<>(4294967295L, -1L))));
      case "builtin.ints" -> c(Codecs.list(Codecs.INT), List.of(n(0), n(-1), n(1), big("-18446744073709551617")));
      case "builtin.bigNats" -> c(Codecs.list(Codecs.NAT), List.of(
          n(7).pow(Integer.parseInt(args.get(0))), BigInteger.TEN.pow(Integer.parseInt(args.get(0))).add(n(1))));
      case "builtin.bigInts" -> c(Codecs.list(Codecs.INT), List.of(
          n(7).pow(Integer.parseInt(args.get(0))).negate(), BigInteger.TEN.pow(Integer.parseInt(args.get(0))).add(n(1)).negate()));
      case "builtin.map" -> c(Codecs.map(Codecs.prod(Codecs.STRING, Codecs.NAT), Codecs.BOOL), mapOf(List.of(
          new Pair<>(new Pair<>("b", n(2)), true), new Pair<>(new Pair<>("a", n(10)), false),
          new Pair<>(new Pair<>("a", n(9)), true))));
      case "builtin.set" -> c(Codecs.set(Codecs.STRING), setOf(List.of("z", "é", "𝄞", "\ue000", "a")));
      case "builtin.treeMap" -> c(Codecs.treeMap("string", Codecs.STRING, Codecs.NAT),
          leanto.rt.TreeMap.of("string", List.of(new Pair<>("z", n(1)), new Pair<>("", n(2)),
              new Pair<>("é", n(3)), new Pair<>("😀", n(4)), new Pair<>("a", n(5)), new Pair<>("a", n(6)))));
      case "builtin.treeSet" -> c(Codecs.treeSet("int", Codecs.INT),
          leanto.rt.TreeMap.setOf("int", List.of(n(3), n(-1), n(2), n(3))));
      case "builtin.unit" -> c(Codecs.UNIT, Unit.UNIT);
      case "builtin.nestedOptions" -> c(Codecs.list(Codecs.option(Codecs.option(Codecs.NAT))),
          List.of(Optional.empty(), Optional.of(Optional.<BigInteger>empty()), Optional.of(Optional.of(n(0)))));
      case "builtin.optionMap" -> c(Codecs.map(Codecs.STRING, Codecs.option(Codecs.NAT)),
          mapOf(List.of(new Pair<>("a", Optional.<BigInteger>empty()), new Pair<>("b", Optional.of(n(2))))));
      case "nested.slots" -> c(NestedOption.Slots.CODEC,
          NestedOption.mkSlots(NestedOption.parseNested(args.get(0)), args.get(1).equals("t")));
      case "generic.holder" -> c(GenericOption.Holder_at_OptionT.codec(Codecs.NAT),
          GenericOption.mkHolder(GenericOption.parseOpts(args.get(0))));
      case "generic.holderOpts" -> c(GenericOption.Holder_at_OptionT.codec(Codecs.NAT),
          GenericOption.holderOfOpts(GenericOption.parseOpts(args.get(0))));
      // JSON keys and tags are Lean's names, not the generated identifiers
      case "names.rate" -> c(JsonNames.Rate.CODEC, JsonNames.mkRate(big(args.get(0))));
      case "names.shapes" -> c(Codecs.list(JsonNames.Shape.CODEC), JsonNames.mkShapes(big(args.get(0))));
      case "names.dir" -> c(JsonNames.Dir.CODEC, JsonNames.mkDir(big(args.get(0))));
      case "trees.full" -> c(Trees.Tree.CODEC, Trees.treeFull(big(args.get(0)), big(args.get(1)), "n"));
      case "trees.path" -> c(Trees.Tree.CODEC, Trees.treePath(big(args.get(0))));
      case "trees.value" -> c(Trees.Value.CODEC, Trees.valueSample(big(args.get(0))));
      case "trees.expr" -> c(Trees.Expr.CODEC, Trees.exprChain(big(args.get(0))));
      default -> throw new AssertionError("no Java case for " + kind);
    };
  }

  @Test
  @SuppressWarnings("unchecked")
  void codecsAgreeWithLeansEncodingOnEveryVector() throws IOException {
    List<Map<String, Object>> vs =
        (List<Map<String, Object>>) Json.parse(Files.readString(Path.of("tests/vectors/codecs.json")));
    TreeSet<String> seen = new TreeSet<>();
    for (Map<String, Object> v : vs) {
      String kind = (String) v.get("kind");
      List<String> args = (List<String>) v.get("args");
      seen.add(kind);
      kase(kind, args).accept((String) v.get("json"), kind + " " + String.join(" ", args));
    }
    // the TypeScript test's kinds: every one has vectors
    assertEquals(51, seen.size(), "kinds seen: " + seen);
  }

  // Random values: a small seeded generator (the TypeScript and Rust tests').
  private static final class Rand {
    private long seed = 12345;

    int next(int n) {
      seed = (seed * 1103515245 + 12345) % 2147483648L;
      return (int) (seed % n);
    }

    private static final String[] CHARS = {"a", "Z", "0", "\"", "\\", "\n", "\0", "é", "𝄞", "\u2028", "\ue000", "\uffff"};

    String str() {
      StringBuilder s = new StringBuilder();
      for (int k = next(5); k > 0; k--) s.append(CHARS[next(12)]);
      return s.toString();
    }

    BigInteger big() {
      return switch (next(6)) {
        case 0 -> BigInteger.ZERO;
        case 1 -> BigInteger.ONE;
        case 2 -> new BigInteger("18446744073709551615");
        case 3 -> new BigInteger("18446744073709551616");
        case 4 -> new BigInteger("1000000000000000000000000000000");
        default -> BigInteger.valueOf(next(1000));
      };
    }

    <T> List<T> list(Function<Rand, T> f) {
      List<T> out = new ArrayList<>();
      for (int k = next(4); k > 0; k--) out.add(f.apply(this));
      return List.copyOf(out);
    }
  }

  private static <T> void roundTrip(Codec<T> codec, T value) {
    String text = codec.encode(value);
    T back = codec.decode(text);
    assertEquals(value, back, text);
    assertEquals(text, codec.encode(back));
  }

  @Test
  void randomValuesRoundTripAndEncodeDeterministically() {
    Rand r = new Rand();
    Function<Rand, Paxos.Ballot> ballot = q -> new Paxos.Ballot(q.big(), q.big());
    for (int i = 0; i < 2000; i++) {
      switch (i % 7) {
        case 0 -> roundTrip(Codecs.list(Paxos.Packet.CODEC), r.list(q -> {
          Paxos.Msg msg = switch (q.next(4)) {
            case 0 -> new Paxos.Msg.Prepare(ballot.apply(q));
            case 1 -> {
              Paxos.Ballot b = ballot.apply(q);
              Optional<Pair<Paxos.Ballot, String>> accepted =
                  q.next(2) == 1 ? Optional.empty() : Optional.of(new Pair<>(ballot.apply(q), q.str()));
              yield new Paxos.Msg.Promise(b, accepted);
            }
            case 2 -> new Paxos.Msg.Nack(ballot.apply(q), ballot.apply(q));
            default -> new Paxos.Msg.Decided(q.str());
          };
          return new Paxos.Packet(q.big(), q.big(), msg);
        }));
        case 1 -> roundTrip(Codecs.list(Cart.LineItem.CODEC), r.list(q -> new Cart.LineItem(q.str(), q.big(), q.big())));
        case 2 -> roundTrip(Codecs.list(Regress.Pt.CODEC), r.list(q -> {
          BigInteger x = q.big();
          BigInteger y = q.big();
          return new Regress.Pt(x, q.next(2) == 1 ? y.negate() : y);
        }));
        case 3 -> {
          Optional<Integer> fst = r.next(2) == 1 ? Optional.empty() : Optional.of(0x1D11E);
          Optional<Integer> snd = Optional.of(r.next(2) == 1 ? (int) '"' : 0);
          roundTrip(Spike.Pair.codec(Codecs.option(Codecs.CHAR)), new Spike.Pair<>(fst, snd));
        }
        case 4 -> {
          List<Pair<String, ORSet.Tag>> tags = r.list(q -> new Pair<>(q.str(), new ORSet.Tag(q.big(), q.big())));
          roundTrip(ORSet.State.CODEC, new ORSet.State(setOf(tags), setOf(tags.subList(0, Math.min(1, tags.size())))));
        }
        case 5 -> roundTrip(Codecs.map(Codecs.STRING, Codecs.list(Codecs.INT)),
            mapOf(r.list(q -> new Pair<>(q.str(), q.list(p -> p.big().negate())))));
        default -> roundTrip(Codecs.list(Bounded.Lease.CODEC), r.list(q -> {
          long b = new long[] {0, 1, 1000, Rt.MAX53 - 1, Rt.MAX53}[q.next(5)];
          return new Bounded.Lease(q.next(2) == 1 ? -b : b, b);
        }));
      }
    }
  }

  private static String err(Codec<?> codec, String json) {
    return assertThrows(DecodeError.class, () -> codec.decode(json), json).getMessage();
  }

  @Test
  void nat53AndInt53AreJsonNumbers() {
    Bounded.Lease l = new Bounded.Lease(-Rt.MAX53, Rt.MAX53);
    assertEquals("{\"leaseFrom\":-9007199254740991,\"leaseMs\":9007199254740991}", l.toJson());
    assertEquals(l, Bounded.Lease.fromJson(l.toJson()));
    // a whole number written with an exponent or a fraction of zero is that number
    assertEquals(Long.valueOf(1000), Codecs.NAT53.decode("1e3"));
    assertEquals(Long.valueOf(-2), Codecs.INT53.decode("-2.0"));
    String nat53 = "$: expected a Nat53 (a whole number from 0 to 2^53 - 1), got ";
    // numbers are named as JavaScript writes them
    assertEquals(nat53 + "the number 1e+21", err(Codecs.NAT53, "1e21"));
    assertEquals(nat53 + "the number 1e-7", err(Codecs.NAT53, "0.0000001"));
    assertEquals(nat53 + "the number -1", err(Codecs.NAT53, "-1"));
    assertEquals(nat53 + "the number 9007199254740992", err(Codecs.NAT53, "9007199254740992"));
    assertEquals(nat53 + "the number 1.5e+300", err(Codecs.NAT53, "15e299"));
    assertEquals(nat53 + "the number 0.000123", err(Codecs.NAT53, "1.23e-4"));
    assertEquals(nat53 + "the number Infinity", err(Codecs.NAT53, "1e400"));
    assertEquals(nat53 + "the string \"1\"", err(Codecs.NAT53, "\"1\""));
    assertEquals("$.leaseFrom: expected an Int53 (a whole number of magnitude below 2^53), got the number 1.5",
        err(Bounded.Lease.CODEC, "{\"leaseFrom\":1.5,\"leaseMs\":0}"));
  }

  @Test
  void structuresWithMapFieldsRoundTrip() {
    // Raft nodes hold `nextIndex`/`matchIndex : HashMap Nat Nat`
    Raft.Cluster cl = Raft.simulate(raftCfg(1), 99, n(400));
    String text = Raft.Cluster.CODEC.encode(cl);
    assertTrue(text.contains("\"nextIndex\":[["), text);
    assertEquals(cl, Raft.Cluster.CODEC.decode(text));
    // a duplicate key in a map field is rejected at the field's path
    String node = Raft.nodeInit(n(1), List.of(n(0), n(2))).toJson();
    String dup = node.replace("\"nextIndex\":[]", "\"nextIndex\":[[\"0\",\"1\"],[\"0\",\"2\"]]");
    assertEquals("$.nextIndex: duplicate key in a map", err(Raft.Node.CODEC, dup));
  }

  @Test
  void mapsAndSetsEncodeTheSameWhateverTheirInsertionOrder() {
    Codec<Map<String, BigInteger>> m = Codecs.map(Codecs.STRING, Codecs.NAT);
    Map<String, BigInteger> a = mapOf(List.of(new Pair<>("x", n(1)), new Pair<>("𝄞", n(2)), new Pair<>("\ue000", n(3))));
    Map<String, BigInteger> b = mapOf(List.of(new Pair<>("\ue000", n(3)), new Pair<>("x", n(1)), new Pair<>("𝄞", n(2))));
    assertEquals(m.encode(a), m.encode(b));
    // code point order: U+E000 before U+1D11E (UTF-16 order is the other way)
    assertEquals("[[\"x\",\"1\"],[\"\ue000\",\"3\"],[\"𝄞\",\"2\"]]", m.encode(a));
  }

  @Test
  void toJsonAndFromJsonForTypesWithoutParameters() {
    Cart.LineItem item = new Cart.LineItem("a", n(1), n(2));
    assertEquals("{\"sku\":\"a\",\"unitCents\":\"1\",\"qty\":\"2\"}", item.toJson());
    assertEquals(item, Cart.LineItem.fromJson("{\"sku\":\"a\",\"unitCents\":\"1\",\"qty\":\"2\",\"extra\":1}"));
    assertEquals("\"gold\"", Cart.Tier.gold.toJson());
    assertEquals(Cart.Tier.silver, Cart.Tier.fromJson("\"silver\""));
    // a field named `tag` is `tag_` (the discriminant is `tag`)
    Regress.Labeled l = Regress.mkItem("t");
    assertTrue(l.toJson().startsWith("{\"tag\":\"item\",\"tag_\":\"t\","), l.toJson());
    assertEquals(l, Regress.Labeled.fromJson(l.toJson()));
  }

  @Test
  void decodersRejectMalformedInputWithTheJsonPath() {
    String[][] bad = {
      {err(Cart.LineItem.CODEC, "{\"sku\":\"a\",\"unitCents\":1,\"qty\":\"2\"}"), "$.unitCents: expected a Nat as a string of decimal digits, got the number 1"},
      {err(Cart.LineItem.CODEC, "{\"sku\":\"a\",\"qty\":\"2\"}"), "$: missing field \"unitCents\""},
      {err(Cart.LineItem.CODEC, "[]"), "$: expected a LineItem (an object), got an array"},
      {err(Codecs.list(Cart.LineItem.CODEC), "[{\"sku\":\"a\",\"unitCents\":\"1\",\"qty\":\"-2\"}]"), "$[0].qty: expected a Nat as a string of decimal digits, got the string \"-2\""},
      {err(Codecs.NAT, "\"007\""), "$: expected a Nat as a string of decimal digits, got the string \"007\""},
      {err(Codecs.INT, "\"-0\""), "$: expected an Int as a string of decimal digits, got the string \"-0\""},
      {err(Codecs.uint(8), "\"256\""), "$: 256 is out of range for UInt8"},
      {err(Spike.Shape.CODEC, "{\"tag\":\"square\"}"), "$.tag: expected a constructor of Shape (\"circle\", \"rect\", \"empty\"), got the string \"square\""},
      {err(Spike.Shape.CODEC, "{\"tag\":\"rect\",\"w\":\"1\"}"), "$: missing field \"h\""},
      {err(Cart.Tier.CODEC, "\"platinum\""), "$: expected a constructor of Tier (\"basic\", \"silver\", \"gold\"), got the string \"platinum\""},
      {err(Codecs.CHAR, "\"ab\""), "$: expected a Char (a string of one code point), got the string \"ab\""},
      {err(Codecs.CHAR, "\"\\uD800\""), "$: expected a Char (a string of one code point), got the string \"\\ud800\""},
      {err(Codecs.STRING, "\"x\\uDC00\""), "$: a string with a lone surrogate is not a Lean String"},
      {err(Codecs.prod(Codecs.NAT, Codecs.NAT), "[\"1\"]"), "$: expected a pair (an array of 2 elements), got an array"},
      {err(Codecs.set(Codecs.NAT), "[\"1\",\"1\"]"), "$: duplicate element in a set"},
      {err(Codecs.map(Codecs.NAT, Codecs.BOOL), "[[\"1\",true],[\"2\"]]"), "$[1]: expected a [key, value] pair, got an array"},
      {err(Codecs.except(Codecs.STRING, Codecs.NAT), "{\"okay\":\"1\"}"), "$: expected an object {\"ok\": ...} or {\"error\": ...}, got an object"},
      {err(Codecs.option(Codecs.UNIT), "{}"), "$: missing field \"some\""},
      {err(Paxos.Packet.CODEC, "{\"src\":\"0\",\"dst\":\"1\",\"msg\":{\"tag\":\"promise\",\"b\":{\"round\":\"1\",\"node\":\"x\"},\"accepted\":null}}"), "$.msg.b.node: expected a Nat as a string of decimal digits, got the string \"x\""},
      // beyond the TypeScript list: keys that are not identifiers, a missing tag, bad JSON
      {err(Codecs.map(Codecs.STRING, Codecs.NAT), "[[\"a\",true]]"), "$[0][1]: expected a Nat as a string of decimal digits, got the boolean true"},
      {err(Codecs.list(Classes.Money.CODEC), "[{\"cents\":\"1\"},{\"cents\":null}]"), "$[1].cents: expected a Nat as a string of decimal digits, got null"},
      {err(Spike.Shape.CODEC, "{}"), "$.tag: expected a constructor of Shape (\"circle\", \"rect\", \"empty\"), got nothing"},
      // a lone surrogate in the text itself (not escaped): rejected as an escaped one is
      {err(Codecs.STRING, "\"a\uD800b\""), "$: a string with a lone surrogate is not a Lean String"},
      {err(Codecs.list(Codecs.STRING), "[\"é😀\",\"\uDC00\"]"), "$[1]: a string with a lone surrogate is not a Lean String"},
      {err(Codecs.CHAR, "\"\uDC00\""), "$: expected a Char (a string of one code point), got the string \"\\udc00\""},
      {err(Codecs.UNIT, "\uD800"), "$: not JSON: unexpected character at byte 0"},
      {err(Codecs.UNIT, "nul"), "$: not JSON: unexpected character at byte 0"},
      {err(Codecs.list(Codecs.STRING), "[\"é\",]"), "$: not JSON: unexpected character at byte 6"},
      {err(Codecs.UNIT, "null x"), "$: not JSON: trailing input at byte 5"},
    };
    for (String[] b : bad) assertEquals(b[1], b[0]);
    // a string's description is cut at 40 UTF-16 units
    assertEquals("$: expected a Nat as a string of decimal digits, got the string \"" + "x".repeat(40) + "…\"",
        err(Codecs.NAT, "\"" + "x".repeat(50) + "\""));
    // a key that is not an identifier is bracketed in the path
    assertEquals("$[\"a b\"]", Codecs.keyPath("$", "a b"));
  }

  /** A {@code Tree} chain of {@code n + 1} nodes: {@code 2n + 2} nested arrays and objects. */
  private static String deepTree(int n) {
    String node = "{\"tag\":\"node\",\"label\":\"\",\"children\":[";
    return node.repeat(n) + node + "]}" + "]}".repeat(n);
  }

  @Test
  void deeplyNestedJsonIsADecodeErrorNotAStackOverflow() {
    String tooDeep = "$: nested too deeply (more than 100000 arrays and objects)";
    // 100,000 levels decode (on a large stack past 200); 100,001 do not
    assertEquals(49_999, depth(Trees.Tree.CODEC.decode(deepTree(49_999))));
    assertEquals(tooDeep, err(Trees.Tree.CODEC, deepTree(50_000)));
    assertEquals("$[0]: expected a Nat as a string of decimal digits, got an array",
        err(Codecs.list(Codecs.NAT), "[".repeat(100_000) + "]".repeat(100_000)));
    for (int n : new int[] {100_001, 1_000_000}) {
      assertEquals(tooDeep, err(Codecs.list(Codecs.NAT), "[".repeat(n) + "]".repeat(n)));
      assertEquals(tooDeep, err(Codecs.UNIT, "{\"a\":".repeat(n) + "null" + "}".repeat(n)));
      assertEquals(tooDeep, err(Trees.Tree.CODEC, deepTree(n)));
    }
  }

  private static int depth(Trees.Tree t) {
    int d = 0;
    while (!((Trees.Tree.Node) t).children().isEmpty()) {
      t = ((Trees.Tree.Node) t).children().getFirst();
      d++;
    }
    return d;
  }

  @Test
  void longNumbersDecodeInSubquadraticTime() {
    // 200,000 digits: 1 s with new BigInteger(String), which is quadratic
    String nines = "9".repeat(200_000);
    assertEquals(BigInteger.TEN.pow(200_000).subtract(BigInteger.ONE), Codecs.NAT.decode("\"" + nines + "\""));
    assertEquals(BigInteger.TEN.pow(200_000).negate(), Codecs.INT.decode("\"-1" + "0".repeat(200_000) + "\""));
    assertEquals("$: " + nines + " is out of range for UInt64", err(Codecs.uint(64), "\"" + nines + "\""));
  }

  @Test
  void textWithALoneSurrogateKeepsItsOtherCharacters() {
    // the strings around a lone surrogate decode as they would without it
    assertEquals(
        new JsonValue.Arr(List.of(new JsonValue.Str("é😀\u20ac"), new JsonValue.Str("x\uD800"), new JsonValue.Str("\uDC00\uD800"))),
        JsonValue.parse("[\"é😀\u20ac\",\"x\uD800\",\"\uDC00\uD800\"]"));
  }

  @Test
  void decodeErrorsCarryPathAndDetail() {
    DecodeError e = assertThrows(DecodeError.class, () -> Classes.Money.fromJson("{}"));
    assertEquals("$", e.path());
    assertEquals("missing field \"cents\"", e.detail());
  }
}
