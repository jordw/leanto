import gen.Cart;
import gen.Consent;
import gen.Flags;
import gen.Money;
import gen.ORSet;
import gen.Ops;
import gen.Paxos;
import gen.Raft;
import gen.Semver;
import gen.Validators;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.lang.reflect.ParameterizedType;
import java.lang.reflect.RecordComponent;
import java.lang.reflect.Type;
import java.lang.reflect.TypeVariable;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import leanto.Rt;

/**
 * The generated Java against Lean's own answers (tests/fixtures/small/Vectors.lean, tests/fixtures/small/SampleVectors.lean).
 * Values are converted to and from Lean's JSON by the types that the generated code declares.
 */
public final class Check {
  static int bad = 0;

  static Class<?> raw(Type t) {
    return (Class<?>) (t instanceof ParameterizedType p ? p.getRawType() : t);
  }

  static Type arg(Type t, int i) {
    return ((ParameterizedType) t).getActualTypeArguments()[i];
  }

  /** `t`, a component of the record `of`, with the type parameters given. */
  static Type put(Type t, Type of) {
    if (!(t instanceof TypeVariable<?> v)) return t;
    TypeVariable<?>[] ps = raw(of).getTypeParameters();
    for (int i = 0; i < ps.length; i++) if (ps[i].getName().equals(v.getName())) return arg(of, i);
    throw new IllegalStateException("type " + t);
  }

  static String camel(String constant) {
    String[] ps = constant.toLowerCase().split("_");
    for (int i = 1; i < ps.length; i++) ps[i] = ps[i].substring(0, 1).toUpperCase() + ps[i].substring(1);
    return String.join("", ps);
  }

  static String low(String s) {
    return s.substring(0, 1).toLowerCase() + s.substring(1);
  }

  static String field(RecordComponent f) {
    return f.getName().replaceAll("_$", "");
  }

  /** What Lean's JSON has for `v`, a value of type `t`: numbers as strings, lists as arrays. */
  static Object out(Object v, Type t) throws ReflectiveOperationException {
    Class<?> c = raw(t);
    if (c == Rt.List.class) {
      List<Object> r = new ArrayList<>();
      for (Object x : Rt.array((Rt.List<?>) v)) r.add(out(x, arg(t, 0)));
      return r;
    }
    if (c == Rt.Map.class) {
      @SuppressWarnings("unchecked")
      var m = (Rt.Map<String, BigInteger>) v;
      List<Object> r = new ArrayList<>();
      for (Rt.Pair<String, BigInteger> p : Ops.stockList(m)) r.add(Arrays.asList(p.first(), p.second().toString()));
      return r;
    }
    if (v == null || c == String.class || c == boolean.class || c == Boolean.class) return v;
    if (c == long.class || c == Long.class) return Long.toUnsignedString((Long) v);
    if (c == BigInteger.class || c == int.class || c == Integer.class) return v.toString();
    if (c.isEnum()) return camel(((Enum<?>) v).name());
    if (v instanceof List<?> xs) { // an Rt.Array, or the host's list
      List<Object> r = new ArrayList<>();
      for (Object x : xs) r.add(out(x, arg(t, 0)));
      return r;
    }
    if (v instanceof Rt.Pair<?, ?> p) return Arrays.asList(out(p.first(), arg(t, 0)), out(p.second(), arg(t, 1)));
    if (v instanceof Rt.Some<?> s) return out(s.val(), arg(t, 0));
    Map<String, Object> r = new LinkedHashMap<>();
    if (c.isInterface()) r.put("tag", low(v.getClass().getSimpleName()));
    for (RecordComponent f : v.getClass().getRecordComponents()) r.put(field(f), out(f.getAccessor().invoke(v), put(f.getGenericType(), t)));
    return r;
  }

  /** The value of type `t` that `v` is in Lean's JSON. */
  static Object into(Object v, Type t) throws ReflectiveOperationException {
    Class<?> c = raw(t);
    if (c == BigInteger.class) return new BigInteger((String) v);
    if (c == int.class) return Integer.parseInt((String) v);
    if (c == long.class) return Long.parseUnsignedLong((String) v);
    if (v == null || c == String.class || c == boolean.class) return v;
    if (c == Rt.Map.class) {
      Rt.Map<String, BigInteger> m = Ops.noStock();
      for (Object kv : (List<?>) v) m = Ops.stock(m, (String) ((List<?>) kv).get(0), new BigInteger((String) ((List<?>) kv).get(1)));
      return m;
    }
    if (v instanceof List<?> l) {
      List<Object> r = new ArrayList<>();
      for (Object x : l) r.add(into(x, arg(t, 0)));
      return c == Rt.List.class ? Rt.List.copyOf(r) : c == List.class ? r : Rt.Array.copyOf(r);
    }
    if (c.isEnum()) {
      for (Object e : c.getEnumConstants()) if (camel(((Enum<?>) e).name()).equals(v)) return e;
      throw new IllegalArgumentException(v + " of " + c);
    }
    Map<?, ?> m = (Map<?, ?>) v;
    if (c.isInterface()) {
      for (Class<?> k : c.getPermittedSubclasses()) if (low(k.getSimpleName()).equals(m.get("tag"))) return into(v, k);
      throw new IllegalArgumentException(v + " of " + c);
    }
    List<Object> as = new ArrayList<>();
    for (RecordComponent f : c.getRecordComponents()) as.add(into(m.containsKey(field(f)) ? m.get(field(f)) : "", f.getGenericType()));
    return c.getDeclaredConstructors()[0].newInstance(as.toArray());
  }

  static Method method(String name, Class<?>... in) {
    for (Class<?> c : in)
      for (Method m : c.getDeclaredMethods())
        if (m.getName().equals(name) && java.lang.reflect.Modifier.isPublic(m.getModifiers())) return m;
    throw new IllegalArgumentException("no method " + name);
  }

  static Object call(Method m, List<?> args) throws ReflectiveOperationException {
    Type[] ts = m.getGenericParameterTypes();
    if (ts.length != args.size()) throw new IllegalArgumentException(m.getName());
    Object[] as = new Object[ts.length];
    for (int i = 0; i < ts.length; i++) as[i] = into(args.get(i), ts[i]);
    return out(m.invoke(null, as), m.getGenericReturnType());
  }

  static void check(String what, Object got, Object want) {
    if (Objects.equals(got, want)) return;
    if (++bad <= 5) System.out.println("DIFF " + what + "\n got " + got + "\nLean " + want);
  }

  static List<?> list(Object x) {
    return (List<?>) x;
  }

  static BigInteger n(Object s) {
    return new BigInteger(s.toString());
  }

  static Object churn(int k) throws ReflectiveOperationException {
    Rt.Map<String, BigInteger> m = Ops.noStock();
    for (int i = 0; i < 200; i++) m = Ops.stock(m, String.valueOf(i * k % 211), BigInteger.valueOf(i + 1));
    for (int i = 0; i < 100; i++) m = Ops.remove(m, String.valueOf(i * k % 211));
    return out(m, Ops.class.getMethod("noStock").getGenericReturnType());
  }

  static Object paxos(List<?> a) {
    var c = Paxos.simulate(new Paxos.Config(n(a.get(0)), n(a.get(1)), n(a.get(2))), Long.parseUnsignedLong((String) a.get(3)), n(a.get(4)));
    return Arrays.asList(Paxos.clusterChosen(c), Paxos.clusterAgrees(c), c.steps().toString(), c.delivered().toString(),
        c.dropped().toString(), "" + c.inflight().size(), Long.toUnsignedString(c.seed()));
  }

  static Object size(Rt.Map<?, ?> m) {
    return m == null ? "0" : m.size().toString();
  }

  static Object orset(List<?> a) {
    List<ORSet.Op> ops = new ArrayList<>();
    for (Object o : list(a.get(1))) {
      List<?> p = list(o);
      BigInteger x = n(p.get(1));
      ops.add(switch (p.get(0).toString()) {
        case "0" -> new ORSet.Op.Add(x, (String) p.get(3));
        case "1" -> new ORSet.Op.Remove(x, (String) p.get(3));
        default -> new ORSet.Op.Merge(x, n(p.get(2)));
      });
    }
    List<Object> r = new ArrayList<>();
    for (ORSet.Replica x : ORSet.run(n(a.get(0)), ops)) {
      ORSet.State s = x.state();
      r.add(Arrays.asList(ORSet.elements(ORSet.stateElements(s)), size(s.adds().tree()), size(s.removed().tree()), ORSet.stateContains(s, "e3")));
    }
    return r;
  }

  static Object raft(List<?> a) throws ReflectiveOperationException {
    var cfg = new Raft.Config(n(a.get(0)), n(4), n(12), n(6), n(2), n(2), n(a.get(1)), n(5));
    var c = Raft.simulate(cfg, Long.parseUnsignedLong((String) a.get(2)), n(a.get(3)));
    List<Object> committed = new ArrayList<>();
    for (var e : c.committed()) committed.add(Arrays.asList(e.term().toString(), e.cmd()));
    List<Object> nodes = new ArrayList<>();
    for (var x : c.nodes()) nodes.add(Arrays.asList(x.currentTerm().toString(), "" + x.log().size(), x.commitIndex().toString()));
    return Arrays.asList(out(Raft.clusterLeaders(c), method("clusterLeaders", Raft.class).getGenericReturnType()), committed, nodes,
        Raft.clusterElectionSafety(c), Raft.clusterLogMatching(c), Raft.clusterStateMachineSafety(c), Raft.clusterLeaderCompleteness(c),
        c.delivered().toString(), c.dropped().toString(), c.duplicated().toString(), c.crashes().toString(), c.partitions().toString(),
        c.requests().toString(), Long.toUnsignedString(c.seed()));
  }

  static Semver.Version ver(Object s) {
    return Semver.versionParse((String) s);
  }

  static Object sample(String f, List<?> a) throws ReflectiveOperationException {
    return switch (f) {
      case "roundTrip" -> ver(a.get(0)) == null ? null : Semver.versionToString(ver(a.get(0)));
      case "compare" -> camel(Semver.versionCompare(ver(a.get(0)), ver(a.get(1))).name());
      case "satisfies" -> Semver.satisfies((String) a.get(0), ver(a.get(1)));
      case "paxos" -> paxos(a);
      case "orset" -> orset(a);
      case "raft" -> raft(a);
      default -> call(method(f, Money.class, Validators.class, Flags.class), a);
    };
  }

  interface Wrong {
    Object run();
  }

  static void refused(String place, Wrong f) {
    try {
      f.run();
      System.out.println("not refused: " + place);
    } catch (IllegalArgumentException e) {
      if (e.getMessage().startsWith(place + ": expected")) return;
      System.out.println("refused for another reason: " + place + ": " + e.getMessage());
    }
    bad++;
  }

  public static void main(String[] dir) throws ReflectiveOperationException, java.io.IOException {
    List<?> rows = list(Json.parse(Files.readString(Path.of(dir[0], "ops.json"))));
    Set<String> names = new TreeSet<>();
    for (Object row : rows) {
      String f = (String) list(row).get(0);
      List<?> as = list(list(row).get(1));
      names.add(f);
      Object got = f.equals("churn") ? churn(Integer.parseInt((String) as.get(0))) : call(method(f, Ops.class, Cart.class), as);
      check(f + " " + as, got, list(row).get(2));
    }
    System.out.println(rows.size() - bad + " of " + rows.size() + " agree with Lean, " + names.size() + " functions");
    // Lists fixture against Lean's answers (boundary wrappers are trusted code).
    if (!Ops.totalBag(new Ops.Bag(Rt.Array.of(n(1), n(2), n(3)), "x")).equals(n(6))) throw new AssertionError("totalBag");
    if (!Ops.totalBag(new Ops.Bag(Rt.Array.of(), "")).equals(n(0))) throw new AssertionError("totalBag empty");
    var bag = Ops.bagOf(List.of(n(4), n(5)), "y");
    if (!bag.label().equals("y") || !bag.items().equals(List.of(n(4), n(5)))) throw new AssertionError("bagOf");
    if (!Ops.shifted(List.of(new Rt.Pair<>(n(10), Rt.Array.of(n(1), n(2))), new Rt.Pair<>(n(100), Rt.Array.of(n(3))))).equals(List.of(n(11), n(12), n(103)))) throw new AssertionError("shifted");
    if (!Ops.shifted(List.of()).isEmpty()) throw new AssertionError("shifted empty");
    if (!Ops.sumOpt(Rt.Array.of(n(1), n(2))).equals(n(3)) || !Ops.sumOpt(null).equals(n(0))) throw new AssertionError("sumOpt");
    if (!Ops.cmdSize(new Ops.Cmd.Login(Rt.Array.of("a", "b"))).equals(n(2))) throw new AssertionError("cmdSize login");
    if (!Ops.cmdSize(new Ops.Cmd.Login(null)).equals(n(0))) throw new AssertionError("cmdSize login none");
    if (!Ops.cmdSize(new Ops.Cmd.Ping()).equals(n(1))) throw new AssertionError("cmdSize ping");
    if (!Ops.cmdSize(new Ops.Cmd.Store(new Ops.Inner(Rt.Array.of("x", "y"), n(2)))).equals(n(4))) throw new AssertionError("cmdSize store");
    if (!(Ops.cmdOf(n(0)) instanceof Ops.Cmd.Ping)) throw new AssertionError("cmdOf 0");
    if (!(Ops.cmdOf(n(5)) instanceof Ops.Cmd.Login c5) || !c5.sessions().equals(List.of("a", "b"))) throw new AssertionError("cmdOf 5");
    var inn = Ops.innerOf(List.of("t"), n(3));
    if (!inn.tags().equals(List.of("t")) || !inn.n().equals(n(3))) throw new AssertionError("innerOf");
    if (!(Ops.wrapCmd(new Ops.Inner(Rt.Array.of("x"), n(2))) instanceof Ops.Cmd.Store wc) || !wc.inner().tags().equals(List.of("x")) || !wc.inner().n().equals(n(2))) throw new AssertionError("wrapCmd");
    if (!Ops.cmdTotal(new Ops.Cmd.Ping()).equals(n(4))) throw new AssertionError("cmdTotal");

    int before = bad;
    int n = 0;
    Map<?, ?> data = (Map<?, ?>) Json.parse(Files.readString(Path.of(dir[0], "samples.json")));
    for (Object row : list(data.get("rows"))) {
      n++;
      List<?> as = list(list(row).get(1));
      check(list(row).get(0) + " " + as, sample((String) list(row).get(0), as), list(row).get(2));
    }
    Set<Object> asked = new LinkedHashSet<>();
    Type step = method("start", Consent.class).getGenericReturnType();
    for (Object o : list(data.get("runs"))) {
      Map<?, ?> run = (Map<?, ?>) o;
      List<?> responses = list(run.get("responses"));
      var s = Consent.start((Consent.ConsentRequest) into(run.get("request"), Consent.ConsentRequest.class));
      int i = 0;
      for (Object want : list(run.get("steps"))) {
        n++;
        check("consent", out(s, step), want);
        if (!(s instanceof Consent.Step.Await<Consent.State, Consent.Request, Consent.Outcome> w)) {
          asked.add("done");
          break;
        }
        asked.add(low(w.request().getClass().getSimpleName()));
        if (i == responses.size()) break;
        s = Consent.resume(w.state(), (Consent.Response) into(responses.get(i++), Consent.Response.class));
      }
    }
    System.out.println(n - (bad - before) + " of " + n + " sample answers agree with Lean; consent asked for: " + asked);

    // What is not a value of the argument's type is refused, and says where.
    BigInteger one = BigInteger.ONE;
    var cfg = new Paxos.Config(n(3), n(0), n(0));
    refused("tierPct: a", () -> Cart.tierPct(null));
    refused("format: cents", () -> Money.format(null));
    refused("parse: s", () -> Money.parse(null));
    refused("parse: s", () -> Money.parse("\ud800"));
    refused("parse: s", () -> Money.parse("a\udc00b"));
    refused("simulate: steps", () -> Paxos.simulate(cfg, 1, n(-1)));
    refused("simulate: cfg", () -> Paxos.simulate(null, 1, one));
    refused("Config.size", () -> new Paxos.Config(null, one, one));
    refused("Ballot.node", () -> new Paxos.Ballot(one, n(-1)));
    refused("ledgerBalance: charges", () -> Money.ledgerBalance(Arrays.asList(one, null)));
    refused("arrs: xs", () -> Ops.arrs(Rt.Array.of(one, n(-2)), one, one));
    refused("arrs: xs", () -> Ops.arrs(null, one, one));
    refused("shift: c", () -> Ops.shift(0xD800));
    refused("u8: a", () -> Ops.u8(256, 1));
    refused("u32: b", () -> Ops.u32(1, -1));
    refused("initials: names", () -> Ops.initials(Arrays.asList("a", null)));
    System.out.println("16 wrong arguments tried");

    Rt.List<Integer> a = null;
    Rt.List<Integer> b = null;
    for (int i = 0; i < 1_000_000; i++) {
      a = new Rt.List<>(i, a);
      b = new Rt.List<>(i, b);
    }
    if (!a.equals(b) || a.hashCode() != b.hashCode() || a.equals(a.tail()) || a.tail().equals(a)) {
      System.out.println("equality of long lists");
      bad++;
    }
    if (bad > 0) System.exit(1);
  }
}
