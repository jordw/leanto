// leanto runtime for Java. Copied next to generated code by `leanto gen`.
//
// Only the operations whose Java behaviour differs from Lean's, or that the
// JDK has no one-call form for, live here (docs/design.md §3.4); everything else
// prints as a native operator or method. `Nat` and `Int` are `BigInteger`;
// `UInt8`..`UInt64` are `long` holding the unsigned value (for `UInt64`, its
// bit pattern). Lists are immutable `java.util.List`s.
package leanto.rt;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.function.BiFunction;
import java.util.function.Function;

/** Helpers called by generated code. */
// ReferenceEquality: identity is what these comparisons mean (a result that is
// its argument keeps sharing it; ASCII is a sentinel; a cache keyed by the
// string object), never a stand-in for equals (Error Prone runs on this file:
// tests/lanes/java.sh)
@SuppressWarnings("ReferenceEquality")
public final class Rt {
  private Rt() {}

  /** The leanto version this runtime belongs to. */
  public static final String VERSION = "0.7.3";

  /**
   * Exists only in this version of the runtime. Generated code compiled against
   * the runtime as a jar refers to the field of the leanto version that
   * generated it, so a runtime of another version fails to compile ("cannot
   * find symbol"): the runtime's internals change between leanto versions.
   */
  public static final String VERSION_0_7_3 = VERSION;

  private static final BigInteger INT_MAX = BigInteger.valueOf(Integer.MAX_VALUE);

  // Lists and maps at the boundary with host code (docs/guide.md, "Java"):
  // every list leanto builds is a Frozen or an Owned, which host code cannot
  // change, or an immutable JDK list. A list or map that host code passes in
  // (a `@[leanto]` function's parameter, a record component) is copied unless
  // it is one of those, so that later changes by the host cannot reach a
  // Lean value: the copy is O(n), its check O(1).

  /** A list leanto built: a read-only view of a list nothing else changes. */
  public static final class Frozen<A> extends java.util.AbstractList<A> implements java.util.RandomAccess {
    private final List<A> xs;

    Frozen(List<A> xs) {
      this.xs = xs;
    }

    @Override
    public A get(int i) {
      return xs.get(i);
    }

    @Override
    public int size() {
      return xs.size();
    }

    @Override
    public List<A> subList(int from, int to) {
      return new Frozen<>(xs.subList(from, to));
    }
  }

  /**
   * A list that leanto updates in place while nothing else holds it (Leanto/InPlace.lean, {@link
   * #own}). Host code reads it as any list; its {@code List} mutators throw.
   */
  public static final class Owned<A> extends ArrayList<A> {
    private static final long serialVersionUID = 1L;

    Owned(java.util.Collection<? extends A> xs) {
      super(xs);
    }

    void push(A x) {
      super.add(x);
    }

    void pushAll(java.util.Collection<? extends A> ys) {
      super.addAll(ys);
    }

    void put(int i, A x) {
      super.set(i, x);
    }

    private static UnsupportedOperationException readOnly() {
      return new UnsupportedOperationException("a list leanto built cannot be changed");
    }

    @Override
    public boolean add(A x) {
      throw readOnly();
    }

    @Override
    public void add(int i, A x) {
      throw readOnly();
    }

    @Override
    public boolean addAll(java.util.Collection<? extends A> c) {
      throw readOnly();
    }

    @Override
    public boolean addAll(int i, java.util.Collection<? extends A> c) {
      throw readOnly();
    }

    @Override
    public A set(int i, A x) {
      throw readOnly();
    }

    @Override
    public A remove(int i) {
      throw readOnly();
    }

    @Override
    public boolean remove(Object o) {
      throw readOnly();
    }

    @Override
    public boolean removeAll(java.util.Collection<?> c) {
      throw readOnly();
    }

    @Override
    public boolean retainAll(java.util.Collection<?> c) {
      throw readOnly();
    }

    @Override
    public boolean removeIf(java.util.function.Predicate<? super A> p) {
      throw readOnly();
    }

    @Override
    public void replaceAll(java.util.function.UnaryOperator<A> f) {
      throw readOnly();
    }

    @Override
    public void sort(java.util.Comparator<? super A> c) {
      throw readOnly();
    }

    @Override
    public void clear() {
      throw readOnly();
    }

    @Override
    protected void removeRange(int from, int to) {
      throw readOnly();
    }

    @Override
    public A removeFirst() {
      throw readOnly();
    }

    @Override
    public A removeLast() {
      throw readOnly();
    }

    @Override
    public void addFirst(A x) {
      throw readOnly();
    }

    @Override
    public void addLast(A x) {
      throw readOnly();
    }

    @Override
    public List<A> subList(int from, int to) {
      return new Frozen<>(super.subList(from, to));
    }
  }

  /** {@code out}, which nothing else holds, as a list leanto built. */
  static <A> List<A> frozen(List<A> out) {
    return new Frozen<>(out);
  }

  // the JDK's immutable lists and maps (whose elements may still be host lists)
  private static final Set<Class<?>> IMMUTABLE = Set.copyOf(List.of(
      List.of().getClass(), List.of(1).getClass(), List.of(1, 2, 3).getClass(),
      List.of(1, 2, 3).subList(0, 2).getClass(), Collections.nCopies(2, 1).getClass(),
      Collections.emptyList().getClass(), Collections.singletonList(1).getClass(),
      Map.of().getClass(), Map.of(1, 1).getClass(), Map.of(1, 1, 2, 2).getClass(),
      Collections.emptyMap().getClass()));

  /** A list or map parameter or component from host code, kept or copied. */
  public static <A> List<A> inList(List<A> xs) {
    if (xs instanceof Frozen || xs instanceof Owned || IMMUTABLE.contains(xs.getClass())) return xs;
    return new Frozen<>(new ArrayList<>(xs));
  }

  private static <E, A> Result<E, A> inResult(Result<E, A> r, java.util.function.UnaryOperator<E> e, java.util.function.UnaryOperator<A> a) {
    return switch (r) {
      case Result.Ok<E, A>(A x) -> {
        A y = a.apply(x);
        yield y == x ? r : new Result.Ok<>(y);
      }
      case Result.Err<E, A>(E x) -> {
        E y = e.apply(x);
        yield y == x ? r : new Result.Err<>(y);
      }
    };
  }

  // Values at the boundary with host code (docs/guide.md, "Values your code passes in"):
  // a `@[leanto]` function checks its arguments, and a public record its
  // components, against their Lean types, which Java's cannot express (a
  // `Nat` is a `BigInteger`, a `UInt8` a `long`, a `Char` an `int`, and any
  // reference may be null). A value outside its Lean type throws (null: a
  // NullPointerException; otherwise an IllegalArgumentException) naming
  // where it was passed (`what`), instead of giving a result Lean cannot.
  // Lists and maps leanto built are trusted (their elements were checked
  // when they came in): their check is O(1); a host list is checked once, as
  // it is copied (or, immutable, wrapped).

  private static NullPointerException isNull(String what) {
    return new NullPointerException(what + " is null (Lean values are never null)");
  }

  private static IllegalArgumentException notIn(String what, Object v, String type) {
    return new IllegalArgumentException(what + ": " + v + " is not a " + type);
  }

  /** A reference that must not be null (every Lean value). */
  public static <A> A inSome(A x, String what) {
    if (x == null) throw isNull(what);
    return x;
  }

  /** A {@code Nat}: not negative. */
  public static BigInteger inNat(BigInteger x, String what) {
    if (x == null) throw isNull(what);
    if (x.signum() < 0) throw notIn(what, x, "Nat (it is negative)");
    return x;
  }

  /** A {@code Fin n}: a {@code Nat} below {@code n}. */
  public static BigInteger inFin(BigInteger x, BigInteger n, String what) {
    if (x == null) throw isNull(what);
    if (x.signum() < 0 || x.compareTo(n) >= 0) throw notIn(what, x, "Fin " + n);
    return x;
  }

  /** A {@code UInt8}, {@code UInt16} or {@code UInt32} ({@code bits}): in [0, 2^bits). */
  public static long inUInt(long x, int bits, String what) {
    if (bits < 64 && (x >>> bits) != 0) throw notIn(what, x, "UInt" + bits);
    return x;
  }

  /** {@link #inUInt(long, int, String)} of a boxed value. */
  public static Long inUInt(Long x, int bits, String what) {
    if (x == null) throw isNull(what);
    inUInt(x.longValue(), bits, what);
    return x;
  }

  /** An {@code Int8}…{@code Int64}: a sign-extended long in [-2^(bits-1), 2^(bits-1)-1]. */
  public static long inSint(long x, int bits, String what) {
    long lo = bits == 64 ? Long.MIN_VALUE : -(1L << (bits - 1));
    long hi = (1L << (bits - 1)) - 1;
    if (x < lo || x > hi) throw notIn(what, x, "Int" + bits);
    return x;
  }

  /** {@link #inSint(long, int, String)} of a boxed value. */
  public static Long inSint(Long x, int bits, String what) {
    if (x == null) throw isNull(what);
    inSint(x.longValue(), bits, what);
    return x;
  }

  /** A {@code Char}: a Unicode scalar value (not a surrogate, at most U+10FFFF). */
  public static int inChar(int c, String what) {
    if (c < 0 || c > 0x10FFFF || (c >= 0xD800 && c <= 0xDFFF)) {
      throw notIn(what, "U+" + Integer.toHexString(c).toUpperCase(java.util.Locale.ROOT), "Char (a Unicode scalar value)");
    }
    return c;
  }

  /** A {@code Float}: any {@code double} is one (a NaN included, as in Lean). */
  public static double inFloat(double x, String what) {
    return x;
  }

  /** {@link #inFloat(double, String)} of a boxed value. */
  public static Double inFloat(Double x, String what) {
    if (x == null) throw isNull(what);
    return x;
  }

  /** {@link #inChar(int, String)} of a boxed value. */
  public static Integer inChar(Integer c, String what) {
    if (c == null) throw isNull(what);
    inChar(c.intValue(), what);
    return c;
  }

  /** A {@code Leanto.Nat53} ({@code signed} false) or {@code Int53}: magnitude at most 2^53 - 1. */
  public static long in53(long x, boolean signed, String what) {
    if (x > MAX53 || x < (signed ? -MAX53 : 0)) throw notIn(what, x, signed ? "Int53" : "Nat53");
    return x;
  }

  /** {@link #in53(long, boolean, String)} of a boxed value. */
  public static Long in53(Long x, boolean signed, String what) {
    if (x == null) throw isNull(what);
    in53(x.longValue(), signed, what);
    return x;
  }

  // strings checked lately, by identity: a record updated in a loop passes
  // the same String again (a race only loses an entry: Strings are immutable)
  private static final String[] CHECKED = new String[64];

  /** A {@code String}: Lean's are UTF-8, so a Java string with a lone surrogate is none. */
  public static String inString(String s, String what) {
    if (s == null) throw isNull(what);
    int n = s.length();
    if (n <= 32) {
      checkScalars(s, what);
      return s;
    }
    int slot = System.identityHashCode(s) & (CHECKED.length - 1);
    if (CHECKED[slot] == s) return s;
    checkScalars(s, what);
    CHECKED[slot] = s;
    return s;
  }

  private static void checkScalars(String s, String what) {
    int n = s.length();
    for (int i = 0; i < n; i++) {
      char c = s.charAt(i);
      if (Character.isSurrogate(c)) {
        if (Character.isHighSurrogate(c) && i + 1 < n && Character.isLowSurrogate(s.charAt(i + 1))) {
          i++;
          continue;
        }
        throw new IllegalArgumentException(what + ": a string with a lone surrogate (U+"
            + Integer.toHexString(c).toUpperCase(java.util.Locale.ROOT) + " at index " + i
            + ") is not a Lean String (valid UTF-8)");
      }
    }
  }

  /** A list from host code, its elements checked and kept or copied by {@code in}. */
  public static <A> List<A> inList(List<A> xs, java.util.function.UnaryOperator<A> in, String what) {
    if (xs == null) throw isNull(what);
    if (xs instanceof Frozen || xs instanceof Owned) return xs;
    ArrayList<A> out = new ArrayList<>(xs.size());
    boolean same = IMMUTABLE.contains(xs.getClass());
    for (A x : xs) {
      A y = in.apply(x);
      same &= y == x;
      out.add(y);
    }
    // an immutable list, checked: wrapped (O(1)) so that it is not checked again
    return new Frozen<>(same ? xs : out);
  }

  /** {@link #inList(List, java.util.function.UnaryOperator, String)} of elements checked for null only. */
  public static <A> List<A> inList(List<A> xs, String what) {
    return inList(xs, x -> inSome(x, what), what);
  }

  /** A {@code Vector α n} from host code: exactly {@code n} elements. */
  public static <A> List<A> inVector(List<A> xs, long n, java.util.function.UnaryOperator<A> in, String what) {
    List<A> ys = inList(xs, in, what);
    if (ys.size() != n) {
      throw new IllegalArgumentException(what + ": a list of " + ys.size() + " elements is not a Vector of " + n);
    }
    return ys;
  }

  /** A map from host code, its keys and values checked and kept or copied. */
  public static <K, V> Map<K, V> inMap(Map<K, V> m, java.util.function.UnaryOperator<K> k, java.util.function.UnaryOperator<V> v, String what) {
    if (m == null) throw isNull(what);
    if (m instanceof PMap) return m;
    HashMap<K, V> out = new HashMap<>();
    for (Map.Entry<K, V> e : m.entrySet()) out.put(k.apply(e.getKey()), v.apply(e.getValue()));
    return PMap.of(out);
  }

  /** An {@code Option} from host code. */
  public static <A> Optional<A> inOption(Optional<A> o, java.util.function.UnaryOperator<A> in, String what) {
    if (o == null) throw isNull(what);
    if (o.isEmpty()) return o;
    A y = in.apply(o.get());
    return y == o.get() ? o : Optional.of(y);
  }

  /** A pair from host code. */
  public static <A, B> Pair<A, B> inPair(Pair<A, B> p, java.util.function.UnaryOperator<A> a, java.util.function.UnaryOperator<B> b, String what) {
    if (p == null) throw isNull(what);
    A x = a.apply(p.fst());
    B y = b.apply(p.snd());
    return x == p.fst() && y == p.snd() ? p : new Pair<>(x, y);
  }

  /** An {@code Except} from host code. */
  public static <E, A> Result<E, A> inResult(Result<E, A> r, java.util.function.UnaryOperator<E> e, java.util.function.UnaryOperator<A> a, String what) {
    if (r == null) throw isNull(what);
    return inResult(r, e, a);
  }

  /**
   * A value of a type parameter from host code ({@code A} in {@code Box<A>}): its Lean type is not
   * known here (Java erases it), so only what every Lean value satisfies is checked (not null), and
   * the lists and maps it holds, at any depth, are kept or copied by their run-time class.
   */
  @SuppressWarnings("unchecked")
  public static <A> A inAny(A x, String what) {
    if (x == null) throw isNull(what);
    Object y = switch (x) {
      case Frozen<?> f -> f;
      case Owned<?> o -> o;
      case PMap<?, ?> m -> m;
      case List<?> xs -> inList((List<Object>) xs, e -> inAny(e, what), what);
      case Map<?, ?> m -> inMap((Map<Object, Object>) m, k -> inAny(k, what), v -> inAny(v, what), what);
      case Optional<?> o -> inOption((Optional<Object>) o, e -> inAny(e, what), what);
      case Pair<?, ?> p -> inPair((Pair<Object, Object>) p, e -> inAny(e, what), e -> inAny(e, what), what);
      case Result<?, ?> r -> inResult((Result<Object, Object>) r, e -> inAny(e, what), e -> inAny(e, what), what);
      default -> x;
    };
    return (A) y;
  }

  // equals, hashCode and toString of recursive types (audit/java D1): the
  // records of a recursive type (and of the types recursive with it) override
  // the methods the JVM generates, which recurse once per level and overflow
  // the stack on a value a few thousand levels deep (a HashSet of them, a
  // log line), with these loops over an explicit stack. They agree with the
  // generated ones: equal components (lists element by element, maps entry
  // by entry), the same hash for equal values, and the same text.

  /** A record of a recursive type: its components, in order. */
  public interface Deep {
    /** The record's components, in declaration order. */
    Object[] leanto$components();
  }

  /** A stack of objects that may hold null. */
  private static final class Work {
    private Object[] a = new Object[32];
    private int n;

    void push(Object x) {
      if (n == a.length) a = java.util.Arrays.copyOf(a, n * 2);
      a[n++] = x;
    }

    Object pop() {
      Object x = a[--n];
      a[n] = null;
      return x;
    }

    boolean isEmpty() {
      return n == 0;
    }
  }

  /** {@code a.equals(b)} for a record of a recursive type, without recursion. */
  public static boolean deepEquals(Deep a, Object b) {
    Work w = new Work();
    w.push(a);
    w.push(b);
    while (!w.isEmpty()) {
      Object y = w.pop();
      Object x = w.pop();
      if (x == y) continue;
      if (x == null || y == null) return false;
      switch (x) {
        case Deep dx -> {
          if (x.getClass() != y.getClass()) return false;
          Object[] fx = dx.leanto$components();
          Object[] fy = ((Deep) y).leanto$components();
          for (int i = fx.length - 1; i >= 0; i--) {
            w.push(fx[i]);
            w.push(fy[i]);
          }
        }
        case List<?> lx -> {
          if (!(y instanceof List<?> ly) || lx.size() != ly.size()) return false;
          java.util.Iterator<?> ix = lx.iterator();
          java.util.Iterator<?> iy = ly.iterator();
          while (ix.hasNext()) {
            w.push(ix.next());
            w.push(iy.next());
          }
        }
        case Optional<?> ox -> {
          if (!(y instanceof Optional<?> oy) || ox.isPresent() != oy.isPresent()) return false;
          if (ox.isPresent()) {
            w.push(ox.get());
            w.push(oy.get());
          }
        }
        case Pair<?, ?> px -> {
          if (!(y instanceof Pair<?, ?> py)) return false;
          w.push(px.fst());
          w.push(py.fst());
          w.push(px.snd());
          w.push(py.snd());
        }
        case Result.Ok<?, ?> rx -> {
          if (!(y instanceof Result.Ok<?, ?> ry)) return false;
          w.push(rx.value());
          w.push(ry.value());
        }
        case Result.Err<?, ?> rx -> {
          if (!(y instanceof Result.Err<?, ?> ry)) return false;
          w.push(rx.error());
          w.push(ry.error());
        }
        case Map<?, ?> mx -> {
          if (!(y instanceof Map<?, ?> my) || mx.size() != my.size()) return false;
          for (Map.Entry<?, ?> e : mx.entrySet()) {
            Object k = e.getKey();
            if (!my.containsKey(k)) return false;
            w.push(e.getValue());
            w.push(my.get(k));
          }
        }
        default -> {
          if (!x.equals(y)) return false;
        }
      }
    }
    return true;
  }

  /** {@code a.hashCode()} for a record of a recursive type, without recursion. */
  public static int deepHash(Deep a) {
    return hashOf(a);
  }

  private static int hashOf(Object a) {
    Work w = new Work();
    w.push(a);
    int h = 17;
    while (!w.isEmpty()) {
      Object x = w.pop();
      int k;
      switch (x) {
        case null -> k = 0;
        case Deep d -> {
          k = x.getClass().getName().hashCode();
          for (Object c : d.leanto$components()) w.push(c);
        }
        case List<?> l -> {
          k = 0x51ed27 + l.size();
          for (Object e : l) w.push(e);
        }
        case Optional<?> o -> {
          k = o.isPresent() ? 0x3c6ef3 : 0x3c6ef2;
          o.ifPresent(w::push);
        }
        case Pair<?, ?> p -> {
          k = 0x2545f4;
          w.push(p.fst());
          w.push(p.snd());
        }
        case Result.Ok<?, ?> r -> {
          k = 0x6a09e6;
          w.push(r.value());
        }
        case Result.Err<?, ?> r -> {
          k = 0x6a09e7;
          w.push(r.error());
        }
        case Map<?, ?> m -> {
          // the entries in any order: a sum (each entry's hash its own loop)
          k = 0x7f4a7c + m.size();
          for (Map.Entry<?, ?> e : m.entrySet()) {
            k += hashOf(e.getKey()) ^ hashOf(e.getValue());
          }
        }
        default -> k = x.hashCode();
      }
      h = h * 31 + k;
    }
    return h;
  }

  private static final ClassValue<String[]> COMPONENT_NAMES = new ClassValue<>() {
    @Override
    protected String[] computeValue(Class<?> c) {
      java.lang.reflect.RecordComponent[] rc = c.getRecordComponents();
      String[] out = new String[rc == null ? 0 : rc.length];
      for (int i = 0; i < out.length; i++) out[i] = rc[i].getName();
      return out;
    }
  };

  /** Text appended as is by {@link #deepString}. */
  private record Text(String s) {}

  /** {@code a.toString()} for a record of a recursive type (the JVM's format), without recursion. */
  public static String deepString(Deep a) {
    StringBuilder out = new StringBuilder();
    Work w = new Work();
    w.push(a);
    while (!w.isEmpty()) {
      Object x = w.pop();
      switch (x) {
        case Text t -> out.append(t.s());
        case Deep d -> {
          String[] names = COMPONENT_NAMES.get(x.getClass());
          Object[] cs = d.leanto$components();
          out.append(x.getClass().getSimpleName()).append('[');
          w.push(new Text("]"));
          for (int i = cs.length - 1; i >= 0; i--) {
            w.push(cs[i]);
            w.push(new Text((i > 0 ? ", " : "") + (i < names.length ? names[i] : "?") + "="));
          }
        }
        case List<?> l -> {
          out.append('[');
          w.push(new Text("]"));
          Object[] es = l.toArray();
          for (int i = es.length - 1; i >= 0; i--) {
            w.push(es[i]);
            if (i > 0) w.push(new Text(", "));
          }
        }
        case Optional<?> o -> {
          if (o.isEmpty()) {
            out.append("Optional.empty");
          } else {
            out.append("Optional[");
            w.push(new Text("]"));
            w.push(o.get());
          }
        }
        case Pair<?, ?> p -> {
          out.append("Pair[fst=");
          w.push(new Text("]"));
          w.push(p.snd());
          w.push(new Text(", snd="));
          w.push(p.fst());
        }
        case Result.Ok<?, ?> r -> {
          out.append("Ok[value=");
          w.push(new Text("]"));
          w.push(r.value());
        }
        case Result.Err<?, ?> r -> {
          out.append("Err[error=");
          w.push(new Text("]"));
          w.push(r.error());
        }
        case Map<?, ?> m -> {
          out.append('{');
          w.push(new Text("}"));
          List<Map.Entry<?, ?>> es = new ArrayList<>(m.entrySet());
          for (int i = es.size() - 1; i >= 0; i--) {
            w.push(es.get(i).getValue());
            w.push(new Text("="));
            w.push(es.get(i).getKey());
            if (i > 0) w.push(new Text(", "));
          }
        }
        case null -> out.append("null");
        default -> out.append(x);
      }
    }
    return out.toString();
  }

  /**
   * A Lean recursion went deeper than the thread's stack allows: the JVM's {@code
   * StackOverflowError}, caught at the entry point {@code fn} that host code called. leanto emits
   * recursion as recursion (a self tail call is a loop), so the depth a function can reach is the
   * thread's stack (-Xss): see docs/limitations.md, "Recursion depth". leanto never changes it.
   */
  public static final class RecursionTooDeepException extends RuntimeException {
    private static final long serialVersionUID = 1L;

    private final String fn;

    public RecursionTooDeepException(String fn, StackOverflowError cause) {
      super(
          "leanto: recursion too deep in "
              + fn
              + " (stack limit of Java; see docs/limitations.md, \"Recursion depth\")",
          cause);
      this.fn = fn;
    }

    /** The entry point that caught the overflow. */
    public String fn() {
      return fn;
    }
  }

  /** What an entry point {@code fn} throws for the {@code StackOverflowError} it caught. */
  public static RecursionTooDeepException tooDeep(StackOverflowError e, String fn) {
    return new RecursionTooDeepException(fn, e);
  }

  // Deep values and the JSON codecs: generated codecs recurse once per level,
  // so a value nested more deeply than INLINE_LEVELS (of JSON arrays and
  // objects when decoding, of a recursive type's values when encoding) is
  // decoded or encoded on a thread of its own with a large stack, whatever
  // the caller's thread stack (a pool's -Xss512k), up to JsonValue.MAX_DEPTH.

  /** The depth past which {@link Codec#decode} and {@link Codec#encode} move to a large stack. */
  static final int INLINE_LEVELS = 200;

  /** The stack of a thread decoding or encoding a deep value (reserved, used as needed). */
  static final long BIG_STACK = 1L << 30;

  /** Thrown by a recursive type's codec past {@link #INLINE_LEVELS} levels, caught by encode. */
  static final class TooDeep extends RuntimeException {
    private static final long serialVersionUID = 1L;
    // one stackless instance, thrown and caught as a signal (never reported)
    @SuppressWarnings("StaticAssignmentOfThrowable")
    static final TooDeep INSTANCE = new TooDeep();

    private TooDeep() {
      super(null, null, false, false);
    }
  }

  // per thread: the levels being encoded, and 1 inside Codec.encode (2 on its large stack)
  private static final ThreadLocal<int[]> ENCODING = ThreadLocal.withInitial(() -> new int[2]);

  static int[] encoding() {
    return ENCODING.get();
  }

  /**
   * {@code task}'s result, computed on a new thread with a {@link #BIG_STACK} stack; its
   * exception rethrown here; {@code tooDeep}'s if even that stack overflows.
   */
  @SuppressWarnings("unchecked")
  static <T> T onBigStack(java.util.function.Supplier<T> task, java.util.function.Supplier<RuntimeException> tooDeep) {
    Object[] out = new Object[2];
    Thread t = new Thread(null, () -> {
      try {
        out[0] = task.get();
      } catch (Throwable e) {
        out[1] = e;
      }
    }, "leanto-deep-value", BIG_STACK);
    t.setDaemon(true);
    t.start();
    boolean interrupted = false;
    while (true) {
      try {
        t.join();
        break;
      } catch (InterruptedException e) {
        interrupted = true;
      }
    }
    if (interrupted) Thread.currentThread().interrupt();
    Object err = out[1];
    if (err == null) return (T) out[0];
    if (err instanceof StackOverflowError) throw tooDeep.get();
    if (err instanceof RuntimeException e) throw e;
    if (err instanceof Error e) throw e;
    throw new IllegalStateException((Throwable) err);
  }

  // Nat and Int

  /** `Nat` subtraction truncates at zero: `3 - 5 = 0`. */
  public static BigInteger natSub(BigInteger a, BigInteger b) {
    return a.compareTo(b) > 0 ? a.subtract(b) : BigInteger.ZERO;
  }

  /** `Nat` division by zero is zero (`BigInteger.divide` throws). */
  public static BigInteger natDiv(BigInteger a, BigInteger b) {
    if (b.signum() == 0) return BigInteger.ZERO;
    // both below 2^63: long division (BigInteger's allocates a MutableBigInteger each time)
    if (a.bitLength() < 64 && b.bitLength() < 64) return BigInteger.valueOf(a.longValue() / b.longValue());
    return a.divide(b);
  }

  /** `Nat` modulo zero is the dividend. */
  public static BigInteger natMod(BigInteger a, BigInteger b) {
    if (b.signum() == 0) return a;
    if (a.bitLength() < 64 && b.bitLength() < 64) return BigInteger.valueOf(a.longValue() % b.longValue());
    return a.mod(b);
  }

  /**
   * `Int` division is Euclidean (`Int.ediv`): the remainder is never negative.
   * `BigInteger.divide` truncates toward zero instead. Division by zero is zero.
   */
  public static BigInteger intDiv(BigInteger a, BigInteger b) {
    if (b.signum() == 0) return BigInteger.ZERO;
    BigInteger[] qr = a.divideAndRemainder(b); // remainder has the sign of a
    if (qr[1].signum() >= 0) return qr[0];
    return b.signum() > 0 ? qr[0].subtract(BigInteger.ONE) : qr[0].add(BigInteger.ONE);
  }

  /** `Int` modulo (`Int.emod`): in `[0, |b|)`; modulo zero is the dividend. */
  public static BigInteger intMod(BigInteger a, BigInteger b) {
    return b.signum() == 0 ? a : a.mod(b.abs());
  }

  /** `n >>> k` on `Nat`: any shift amount (a huge one gives 0). */
  public static BigInteger shiftRight(BigInteger a, BigInteger k) {
    return k.compareTo(INT_MAX) > 0 ? BigInteger.ZERO : a.shiftRight(k.intValue());
  }

  /** `n <<< k` on `Nat`: `0 <<< k = 0` for any `k`; a result Lean could not
  allocate either (more than 2^31 bits) is out of memory. */
  public static BigInteger shiftLeft(BigInteger a, BigInteger k) {
    if (a.signum() == 0) return a;
    return a.shiftLeft(smallCount(k));
  }

  /** `a ^ b` on `Nat`: `0 ^ b` and `1 ^ b` for any `b`; otherwise as
  `shiftLeft`. */
  public static BigInteger natPow(BigInteger a, BigInteger b) {
    if (b.signum() == 0) return BigInteger.ONE;
    if (a.signum() == 0 || a.equals(BigInteger.ONE)) return a;
    return a.pow(smallCount(b));
  }

  /** A count that makes a value of at least 2^k bits or elements: Lean runs out
  of memory past an `int`, and so does the generated code. */
  static int smallCount(BigInteger k) {
    if (k.compareTo(INT_MAX) > 0) throw new OutOfMemoryError("leanto: a result of 2^" + k + " bits or elements");
    return k.intValue();
  }

  /** `String.length` counts Unicode code points, not UTF-16 units. */
  public static BigInteger stringLength(String s) {
    return BigInteger.valueOf(s.codePointCount(0, s.length()));
  }

  // Char: a code point (`int`), never a UTF-16 `char`

  /** `Char.ofNat`: 0 unless `n` is a Unicode scalar value (not a surrogate, at most U+10FFFF). */
  public static int charOfNat(BigInteger n) {
    if (n.bitLength() > 31) return 0;
    int c = n.intValue();
    return c < 0xD800 || (c > 0xDFFF && c <= 0x10FFFF) ? c : 0;
  }

  /** `String.toList`: the code points. */
  public static List<Integer> stringToList(String s) {
    return s.codePoints().boxed().toList();
  }

  /** `String.toUTF8`: the string's UTF-8 bytes, as `UInt8` values. */
  public static List<Long> stringToUtf8(String s) {
    List<Long> out = new ArrayList<>();
    for (byte b : s.getBytes(java.nio.charset.StandardCharsets.UTF_8)) out.add((long) (b & 0xff));
    return frozen(out);
  }

  /** `String.mk`/`String.ofList`. */
  public static String stringOfList(List<Integer> cs) {
    StringBuilder b = new StringBuilder();
    for (int c : cs) b.appendCodePoint(c);
    return b.toString();
  }

  /** `String.contains` with a string pattern (the empty one occurs
   * everywhere). A UTF-16 match of well-formed text is a match of code points. */
  public static boolean stringContains(String s, String p) {
    return s.contains(p);
  }

  /** `String.replace` with a string pattern: the leftmost non-overlapping
   * occurrences, left to right; an empty pattern matches before every code
   * point (not between the halves of a surrogate pair) and at the end. */
  public static String stringReplace(String s, String p, String r) {
    if (!p.isEmpty()) return s.replace(p, r);
    StringBuilder out = new StringBuilder(r);
    s.codePoints().forEach(c -> out.appendCodePoint(c).append(r));
    return out.toString();
  }

    // String positions (`String.Pos`): UTF-8 byte offsets, as in Lean. A Java
  // string is UTF-16, so the functions below read a UTF-8 copy of it, made
  // once and kept for the last 4 strings used (`utf8Of`); an ASCII string,
  // where a byte offset is a UTF-16 index, needs none. Lean's meaning on any
  // offset: mid-character and past the end too (docs/design.md §3.4).

  private static final byte[] ASCII = new byte[0];
  /** The UTF-8 bytes of the strings used last, least recent first, each keyed
   * by the string object last passed (an equal string held elsewhere would be
   * compared character by character on every lookup). */
  private static final java.util.LinkedHashMap<String, byte[]> UTF8_CACHE = new java.util.LinkedHashMap<>();
  // compared by identity, never by its components' values
  @SuppressWarnings("ArrayRecordComponent")
  private record Utf8Last(String s, byte[] u) {}
  private static volatile Utf8Last utf8Last = new Utf8Last(null, ASCII);

  /** The UTF-8 bytes of {@code s}, or {@code ASCII} for an ASCII string. */
  @SuppressWarnings("StringEquality")
  private static byte[] utf8Of(String s) {
    Utf8Last last = utf8Last;
    if (last.s() == s) return last.u();
    synchronized (UTF8_CACHE) {
      byte[] u = UTF8_CACHE.remove(s);
      if (u == null) {
        u = ASCII;
        for (int i = 0; i < s.length(); i++) {
          if (s.charAt(i) >= 0x80) {
            u = s.getBytes(java.nio.charset.StandardCharsets.UTF_8);
            break;
          }
        }
        if (UTF8_CACHE.size() >= 4) UTF8_CACHE.remove(UTF8_CACHE.keySet().iterator().next());
      }
      UTF8_CACHE.put(s, u);
      utf8Last = new Utf8Last(s, u);
      return u;
    }
  }

  private static int utf8Size(String s, byte[] u) {
    return u == ASCII ? s.length() : u.length;
  }

  /** Whether byte {@code i} (below the size) starts a character. */
  private static boolean charStart(byte[] u, int i) {
    return u == ASCII || (u[i] & 0xC0) != 0x80;
  }

  /** {@code p} as an index if it is below {@code n}, else -1. */
  private static int below(BigInteger p, int n) {
    return p.bitLength() <= 31 && p.intValue() < n ? p.intValue() : -1;
  }

  /** `String.utf8ByteSize`. */
  public static BigInteger stringUtf8Size(String s) {
    return BigInteger.valueOf(utf8Size(s, utf8Of(s)));
  }

  /** `String.Pos.Raw.isValid`: the end, or the start of a character. */
  public static boolean stringIsValid(String s, BigInteger p) {
    byte[] u = utf8Of(s);
    int n = utf8Size(s, u);
    int i = below(p, n);
    return i >= 0 ? charStart(u, i) : p.equals(BigInteger.valueOf(n));
  }

  /** `String.Pos.Raw.get`: the character starting at byte `p`, else `'A'`. */
  public static int stringGet(String s, BigInteger p) {
    byte[] u = utf8Of(s);
    int i = below(p, utf8Size(s, u));
    if (i < 0 || !charStart(u, i)) return 'A';
    if (u == ASCII) return s.charAt(i);
    int b = u[i] & 0xFF;
    int w = b < 0x80 ? 1 : b < 0xE0 ? 2 : b < 0xF0 ? 3 : 4;
    return new String(u, i, w, java.nio.charset.StandardCharsets.UTF_8).codePointAt(0);
  }

  /** `String.Pos.Raw.prev`: the start of the character before `p` (of the
   * one `p` is inside), `p - 1` past the end, `0` at `0`. */
  public static BigInteger stringPrev(String s, BigInteger p) {
    byte[] u = utf8Of(s);
    int n = utf8Size(s, u);
    if (p.signum() == 0) return p;
    if (p.compareTo(BigInteger.valueOf(n)) > 0) return p.subtract(BigInteger.ONE);
    int i = p.intValue() - 1;
    while (i > 0 && !charStart(u, i)) i--;
    return BigInteger.valueOf(i);
  }

  /** The width of the character whose first byte is {@code b}. */
  private static int width(byte b) {
    int x = b & 0xFF;
    return x < 0x80 ? 1 : x < 0xE0 ? 2 : x < 0xF0 ? 3 : 4;
  }

  /** The character at byte {@code i} (a character start below the size). */
  private static int charAt(String s, byte[] u, int i) {
    if (u == ASCII) return s.charAt(i);
    return new String(u, i, width(u[i]), java.nio.charset.StandardCharsets.UTF_8).codePointAt(0);
  }

  /** `find?` and `Pos.find` with a `Char` or a predicate: the first position
   * at or after `q` (a valid one) whose character satisfies `p`. */
  public static Optional<BigInteger> stringFind(String s, Function<Integer, Boolean> p, BigInteger q) {
    byte[] u = utf8Of(s);
    int n = utf8Size(s, u);
    for (int i = q.intValue(); i < n; i += u == ASCII ? 1 : width(u[i])) {
      if (p.apply(charAt(s, u, i))) return Optional.of(BigInteger.valueOf(i));
    }
    return Optional.empty();
  }

  /** `revFind?` and `Pos.revFind?`: the last position before `q` (a valid
   * one) whose character satisfies `p`. */
  public static Optional<BigInteger> stringRevFind(String s, Function<Integer, Boolean> p, BigInteger q) {
    byte[] u = utf8Of(s);
    for (int i = q.intValue(); i > 0;) {
      i--;
      while (i > 0 && !charStart(u, i)) i--;
      if (p.apply(charAt(s, u, i))) return Optional.of(BigInteger.valueOf(i));
    }
    return Optional.empty();
  }

  /** `find?` and `Pos.find` with a string: where `pat` first occurs at or
   * after `q` (a valid position; the empty string occurs at `q`). */
  public static Optional<BigInteger> stringFindStr(String s, String pat, BigInteger q) {
    byte[] u = utf8Of(s);
    if (u == ASCII) {
      int i = s.indexOf(pat, q.intValue());
      return i < 0 ? Optional.empty() : Optional.of(BigInteger.valueOf(i));
    }
    byte[] v = pat.getBytes(java.nio.charset.StandardCharsets.UTF_8);
    outer:
    for (int i = q.intValue(); i + v.length <= u.length; i++) {
      for (int j = 0; j < v.length; j++) if (u[i + j] != v[j]) continue outer;
      return Optional.of(BigInteger.valueOf(i));
    }
    return Optional.empty();
  }

  /** `String.Pos.Raw.extract`: the bytes from `b` to `e`; nothing unless `b`
   * starts a character before `e`, and up to the end if `e` is not a
   * position. */
  public static String stringExtract(String s, BigInteger b, BigInteger e) {
    byte[] u = utf8Of(s);
    int n = utf8Size(s, u);
    int i = below(b, n);
    if (b.compareTo(e) >= 0 || i < 0 || !charStart(u, i)) return "";
    int j = below(e, n);
    int end = j >= 0 && charStart(u, j) ? j : n;
    return u == ASCII ? s.substring(i, end) : new String(u, i, end - i, java.nio.charset.StandardCharsets.UTF_8);
  }

/** `String.splitOn`: an empty separator gives `[s]`; otherwise the parts
   * between the leftmost non-overlapping occurrences, empty ones included. */
  public static List<String> splitOn(String s, String sep) {
    if (sep.isEmpty()) return List.of(s);
    List<String> out = new ArrayList<>();
    int from = 0;
    for (int i = s.indexOf(sep); i >= 0; i = s.indexOf(sep, from)) {
      out.add(s.substring(from, i));
      from = i + sep.length();
    }
    out.add(s.substring(from));
    return frozen(out);
  }

  /** `panic!`, `get!`, `xs[i]!` out of range: like Lean, print the message and
   * go on with the type's `default`. */
  public static <A> A panic(String msg, A dflt) {
    System.err.println(msg);
    return dflt;
  }

  /** A `!` accessor (`xs[i]!`, `Array.set!`, …): when `ok` is false (out of
   * range), print Lean's panic message; the value is the accessor's own. */
  public static <A> A panicUnless(boolean ok, String msg, A v) {
    if (!ok) System.err.println(msg);
    return v;
  }

  // UIntN (as long)

  /** `UInt8`..`UInt32` division: by zero is zero. */
  public static long uintDiv(long a, long b) {
    return b == 0 ? 0 : a / b;
  }

  /** `UInt8`..`UInt32` modulo: modulo zero is the dividend. */
  public static long uintMod(long a, long b) {
    return b == 0 ? a : a % b;
  }

  /** `UInt64` division (unsigned): by zero is zero. */
  public static long uint64Div(long a, long b) {
    return b == 0 ? 0 : Long.divideUnsigned(a, b);
  }

  /** `UInt64` modulo (unsigned): modulo zero is the dividend. */
  public static long uint64Mod(long a, long b) {
    return b == 0 ? a : Long.remainderUnsigned(a, b);
  }

  /** `UInt64.toNat`: the unsigned value of the bit pattern. */
  public static BigInteger uint64ToNat(long a) {
    BigInteger n = BigInteger.valueOf(a);
    return a >= 0 ? n : n.add(BigInteger.ONE.shiftLeft(64));
  }

  // IntN (as a sign-extended long)

  /** The low `bits` bits of `v`, sign-extended back to a long. */
  public static long sintSignExtend(long v, int bits) {
    return switch (bits) {
      case 8 -> (long) (byte) v;
      case 16 -> (long) (short) v;
      case 32 -> (long) (int) v;
      default -> v;
    };
  }

  /** `IntN` signed multiplication wrapping to the width. */
  public static long sintMul(long a, long b, int bits) {
    return sintSignExtend(a * b, bits);
  }

  /** `IntN` division (truncating, `BitVec.sdiv`): by zero is zero; `min / -1`
   * wraps to `min` (Java throws on it for int64). */
  public static long sintDiv(long a, long b, int bits) {
    if (b == 0) return 0;
    if (bits == 64 && a == Long.MIN_VALUE && b == -1) return Long.MIN_VALUE;
    return a / b;
  }

  /** `IntN` modulo (`BitVec.srem`, sign of the dividend): modulo zero is the dividend. */
  public static long sintMod(long a, long b, int bits) {
    return b == 0 ? a : a % b;
  }

  /** `IntN.abs`: wraps at `min` (`-min` overflows to `min`). */
  public static long sintAbs(long a, int bits) {
    if (a < 0) return a == sintMin(bits) ? a : -a;
    return a;
  }

  /** The minimum value of an `IntN`. */
  public static long sintMin(int bits) {
    return bits == 64 ? Long.MIN_VALUE : -(1L << (bits - 1));
  }

  /** `IntN` shift amount: `(amount smod bits)` made non-negative. */
  public static long sintShiftCount(long a, int bits) {
    long r = a % bits;
    return r < 0 ? r + bits : r;
  }

  /** `IntN.pow`: wraps each multiply (the exponent is a Nat). */
  public static long sintPow(long a, BigInteger n, int bits) {
    long acc = 1, base = a;
    BigInteger e = n;
    while (e.signum() != 0) {
      if (e.testBit(0)) acc = sintMul(acc, base, bits);
      base = sintMul(base, base, bits);
      e = e.shiftRight(1);
    }
    return acc;
  }

  /** `IntN.toNat`: negative values map to 0. */
  public static long sintToNat(long a, int bits) {
    return a < 0 ? 0 : a;
  }

  /** `IntN.ofNat`: the natural's value modulo the width, interpreted signed. */
  public static long sintOfNat(BigInteger n, int bits) {
    return sintSignExtend(n.longValue(), bits);
  }

  /** `IntN.ofInt`: the integer's value modulo the width, interpreted signed. */
  public static long sintOfInt(BigInteger i, int bits) {
    return sintSignExtend(i.longValue(), bits);
  }

  // Lists

  /** `List.foldl f init xs`. */
  public static <A, B> B foldl(List<A> xs, B init, BiFunction<B, A, B> f) {
    B acc = init;
    for (A x : xs) acc = f.apply(acc, x);
    return acc;
  }

  /** `List.map f xs`. */
  public static <A, B> List<B> map(List<A> xs, Function<A, B> f) {
    List<B> out = new ArrayList<>(xs.size());
    for (A x : xs) out.add(f.apply(x));
    return frozen(out);
  }

  /** `List.filter p xs`. */
  public static <A> List<A> filter(List<A> xs, Function<A, Boolean> p) {
    List<A> out = new ArrayList<>();
    for (A x : xs) if (p.apply(x)) out.add(x);
    return frozen(out);
  }

  /** `List.any xs p`. */
  public static <A> boolean any(List<A> xs, Function<A, Boolean> p) {
    for (A x : xs) if (p.apply(x)) return true;
    return false;
  }

  /** `List.all xs p`. */
  public static <A> boolean all(List<A> xs, Function<A, Boolean> p) {
    for (A x : xs) if (!p.apply(x)) return false;
    return true;
  }

  /** `List.find? p xs`. */
  public static <A> Optional<A> find(List<A> xs, Function<A, Boolean> p) {
    for (A x : xs) if (p.apply(x)) return Optional.of(x);
    return Optional.empty();
  }

  /** `x :: xs`. */
  public static <A> List<A> cons(A x, List<A> xs) {
    List<A> out = new ArrayList<>(xs.size() + 1);
    out.add(x);
    out.addAll(xs);
    return frozen(out);
  }

  /** `xs ++ ys`. */
  public static <A> List<A> append(List<A> xs, List<A> ys) {
    if (xs.isEmpty()) return ys;
    if (ys.isEmpty()) return xs;
    List<A> out = new ArrayList<>(xs.size() + ys.size());
    out.addAll(xs);
    out.addAll(ys);
    return frozen(out);
  }

  /** `Array.push xs x`. */
  // Leanto.Nat53 and Leanto.Int53 (Leanto/Bounded.lean): longs of magnitude at
  // most 2^53 - 1, saturating at the bound as in Lean.
  public static final long MAX53 = 9007199254740991L;
  private static final BigInteger BIG_MAX53 = BigInteger.valueOf(MAX53);

  private static long sat53(long x) {
    return Math.max(-MAX53, Math.min(x, MAX53));
  }

  public static long n53(BigInteger n) {
    return n.compareTo(BIG_MAX53) > 0 ? MAX53 : n.longValueExact();
  }

  public static long i53(BigInteger n) {
    return n.compareTo(BIG_MAX53) > 0 ? MAX53 : n.compareTo(BIG_MAX53.negate()) < 0 ? -MAX53 : n.longValueExact();
  }

  public static long addN53(long a, long b) {
    return Math.min(a + b, MAX53);
  }

  public static long subN53(long a, long b) {
    return a > b ? a - b : 0;
  }

  public static long mulN53(long a, long b) {
    return Math.min(Math.multiplyHigh(a, b) != 0 ? MAX53 : a * b < 0 ? MAX53 : a * b, MAX53);
  }

  public static long divN53(long a, long b) {
    return b == 0 ? 0 : a / b;
  }

  public static long modN53(long a, long b) {
    return b == 0 ? a : a % b;
  }

  public static long addI53(long a, long b) {
    return sat53(a + b);
  }

  public static long subI53(long a, long b) {
    return sat53(a - b);
  }

  public static long mulI53(long a, long b) {
    long hi = Math.multiplyHigh(a, b), lo = a * b;
    if (hi != (lo >> 63)) return (a < 0) == (b < 0) ? MAX53 : -MAX53;
    return sat53(lo);
  }

  public static long divI53(long a, long b) {
    return sat53(intDiv(BigInteger.valueOf(a), BigInteger.valueOf(b)).longValueExact());
  }

  public static long modI53(long a, long b) {
    return intMod(BigInteger.valueOf(a), BigInteger.valueOf(b)).longValueExact();
  }

  // The stacks of a recursive function turned into a loop (leanto's
  // Unrecurse pass): locals of one call, pushed and popped in place.
  public static <A> List<A> stackNew() {
    return new ArrayList<>();
  }

  public static <A> List<A> stackPush(List<A> s, A x) {
    s.add(x);
    return s;
  }

  public static <A> A stackTop(List<A> s) {
    return s.get(s.size() - 1);
  }

  public static <A> List<A> stackPop(List<A> s) {
    s.remove(s.size() - 1);
    return s;
  }

  public static <A> List<A> push(List<A> xs, A x) {
    List<A> out = new ArrayList<>(xs.size() + 1);
    out.addAll(xs);
    out.add(x);
    return frozen(out);
  }

  /** `List.filterMap f xs`. */
  public static <A, B> List<B> filterMap(List<A> xs, Function<A, Optional<B>> f) {
    List<B> out = new ArrayList<>();
    for (A x : xs) f.apply(x).ifPresent(out::add);
    return frozen(out);
  }

  /** `List.eraseIdx xs i`: out of range leaves the list unchanged. */
  public static <A> List<A> eraseIdx(List<A> xs, BigInteger i) {
    if (i.compareTo(BigInteger.valueOf(xs.size())) >= 0) return xs;
    List<A> out = new ArrayList<>(xs);
    out.remove(i.intValue());
    return frozen(out);
  }

  /** `List.range n` = `[0, …, n-1]`. */
  public static List<BigInteger> range(BigInteger n) {
    int k = smallCount(n);
    List<BigInteger> out = new ArrayList<>(k);
    for (int i = 0; i < k; i++) out.add(BigInteger.valueOf(i));
    return frozen(out);
  }

  /** `List.replicate n a`. */
  public static <A> List<A> replicate(BigInteger n, A a) {
    return Collections.nCopies(smallCount(n), a);
  }

  /** `List.headD xs d`. */
  public static <A> A headD(List<A> xs, A d) {
    return xs.isEmpty() ? d : xs.getFirst();
  }

  /** `List.head? xs`. */
  public static <A> Optional<A> head(List<A> xs) {
    return xs.isEmpty() ? Optional.empty() : Optional.of(xs.getFirst());
  }

  /** `List.getLast? xs`. */
  public static <A> Optional<A> last(List<A> xs) {
    return xs.isEmpty() ? Optional.empty() : Optional.of(xs.getLast());
  }

  /**
   * `xs[i]!`: out of range, Lean panics (a message, then continues) and returns
   * `default`; here it returns {@code dflt}.
   */
  public static <A> A getBang(List<A> xs, BigInteger i, A dflt) {
    return i.compareTo(BigInteger.valueOf(xs.size())) < 0 ? xs.get(i.intValue()) : dflt;
  }

  /** `Array.set! xs i v`: out of range leaves the array unchanged. */
  public static <A> List<A> set(List<A> xs, BigInteger i, A v) {
    if (i.compareTo(BigInteger.valueOf(xs.size())) >= 0) return xs;
    List<A> out = new ArrayList<>(xs);
    out.set(i.intValue(), v);
    return frozen(out);
  }

  // Updates of a list that nothing else holds (Leanto/InPlace.lean decides
  // which): `own` makes the private, modifiable copy; the others change it in
  // place and return it.

  /** A modifiable copy of {@code xs}. */
  public static <A> List<A> own(List<A> xs) {
    return new Owned<>(xs);
  }

  /**
   * `xs.push x` on a list from {@link #own}. Any other list (host code's, passed to a consuming
   * function: Leanto/Own.lean) is copied first, once: the copy is the list updated in place from
   * then on, and the host's list is never changed.
   */
  public static <A> List<A> pushOwned(List<A> xs, A x) {
    Owned<A> o = xs instanceof Owned<A> w ? w : new Owned<>(xs);
    o.push(x);
    return o;
  }

  /** A list built by `::`, as a private list of its elements in reverse
   * (Leanto/InPlace.lean): `x :: xs` is then {@link #pushOwned}. */
  public static <A> List<A> revOwn(List<A> xs) {
    List<A> out = new ArrayList<>(xs);
    Collections.reverse(out);
    return new Owned<>(out);
  }

  /** The list a {@link #revOwn} builder holds (a reversed copy). */
  public static <A> List<A> unrev(List<A> xs) {
    List<A> out = new ArrayList<>(xs);
    Collections.reverse(out);
    return frozen(out);
  }

  /** `xs ++ ys` on a list from {@link #own}; `ys` may be `xs` ({@code addAll} copies it first). */
  public static <A> List<A> appendOwned(List<A> xs, List<A> ys) {
    Owned<A> o = xs instanceof Owned<A> w ? w : new Owned<>(xs);
    o.pushAll(ys);
    return o;
  }

  /** `xs.set i v` on a list from {@link #own}. */
  public static <A> List<A> setOwned(List<A> xs, BigInteger i, A v) {
    if (i.compareTo(BigInteger.valueOf(xs.size())) >= 0) return xs;
    Owned<A> o = xs instanceof Owned<A> w ? w : new Owned<>(xs);
    o.put(i.intValue(), v);
    return o;
  }

  /** `List.sum` on `Nat`/`Int`. */
  public static BigInteger sum(List<BigInteger> xs) {
    BigInteger acc = BigInteger.ZERO;
    for (BigInteger x : xs) acc = acc.add(x);
    return acc;
  }

  /** `List.take n xs`. */
  public static <A> List<A> take(BigInteger n, List<A> xs) {
    return n.compareTo(BigInteger.valueOf(xs.size())) >= 0 ? xs : xs.subList(0, n.intValue());
  }

  /** `List.drop n xs`. */
  public static <A> List<A> drop(BigInteger n, List<A> xs) {
    return n.compareTo(BigInteger.valueOf(xs.size())) >= 0 ? List.of() : xs.subList(n.intValue(), xs.size());
  }

  /** `List.zip xs ys`: pairs up to the shorter length. */
  public static <A, B> List<Pair<A, B>> zip(List<A> xs, List<B> ys) {
    return zipWith(xs, ys, Pair::new);
  }

  /** `List.foldr f init xs`: from the right, without recursion. */
  public static <A, B> B foldr(List<A> xs, B init, BiFunction<A, B, B> f) {
    B acc = init;
    for (int i = xs.size() - 1; i >= 0; i--) acc = f.apply(xs.get(i), acc);
    return acc;
  }

  /** `List.mapIdx`/`Array.mapIdx`: `f` gets each element's index. */
  public static <A, B> List<B> mapIdx(List<A> xs, BiFunction<BigInteger, A, B> f) {
    List<B> out = new ArrayList<>(xs.size());
    for (int i = 0; i < xs.size(); i++) out.add(f.apply(BigInteger.valueOf(i), xs.get(i)));
    return frozen(out);
  }

  /** `List.zipIdx xs n`: each element with its index plus `n`. */
  public static <A> List<Pair<A, BigInteger>> zipIdx(List<A> xs, BigInteger n) {
    List<Pair<A, BigInteger>> out = new ArrayList<>(xs.size());
    for (int i = 0; i < xs.size(); i++) out.add(new Pair<>(xs.get(i), n.add(BigInteger.valueOf(i))));
    return frozen(out);
  }

  /** `List.zipWith f xs ys`: up to the shorter length. */
  public static <A, B, C> List<C> zipWith(List<A> xs, List<B> ys, BiFunction<A, B, C> f) {
    int n = Math.min(xs.size(), ys.size());
    List<C> out = new ArrayList<>(n);
    for (int i = 0; i < n; i++) out.add(f.apply(xs.get(i), ys.get(i)));
    return frozen(out);
  }

  /** `List.partition p xs`: (elements satisfying `p`, the rest), order kept. */
  public static <A> Pair<List<A>, List<A>> partition(List<A> xs, Function<A, Boolean> p) {
    List<A> yes = new ArrayList<>();
    List<A> no = new ArrayList<>();
    for (A x : xs) (p.apply(x) ? yes : no).add(x);
    return new Pair<>(frozen(yes), frozen(no));
  }

  /** `Array.eraseIdx!`: out of range, Lean panics and returns `default`, the empty array. */
  public static <A> List<A> eraseIdxBang(List<A> xs, BigInteger i) {
    return i.compareTo(BigInteger.valueOf(xs.size())) < 0 ? eraseIdx(xs, i) : List.of();
  }

  // `Array` functions with a `start`/`stop` range: `stop` is clamped to the
  // size, and an empty range does nothing.

  private static int clampStop(List<?> xs, BigInteger stop) {
    return stop.compareTo(BigInteger.valueOf(xs.size())) >= 0 ? xs.size() : stop.intValue();
  }

  /** `Array.foldl f init xs start stop`. */
  public static <A, B> B arrayFoldl(BiFunction<B, A, B> f, B init, List<A> xs, BigInteger start, BigInteger stop) {
    int end = clampStop(xs, stop);
    B acc = init;
    for (int i = clampStop(xs, start); i < end; i++) acc = f.apply(acc, xs.get(i));
    return acc;
  }

  /** `Array.any xs p start stop`. */
  public static <A> boolean arrayAny(List<A> xs, Function<A, Boolean> p, BigInteger start, BigInteger stop) {
    int end = clampStop(xs, stop);
    for (int i = clampStop(xs, start); i < end; i++) if (p.apply(xs.get(i))) return true;
    return false;
  }

  /** `Array.all xs p start stop`. */
  public static <A> boolean arrayAll(List<A> xs, Function<A, Boolean> p, BigInteger start, BigInteger stop) {
    return !arrayAny(xs, a -> !p.apply(a), start, stop);
  }

  /** `Array.filter p xs start stop`. */
  public static <A> List<A> arrayFilter(Function<A, Boolean> p, List<A> xs, BigInteger start, BigInteger stop) {
    int end = clampStop(xs, stop);
    List<A> out = new ArrayList<>();
    for (int i = clampStop(xs, start); i < end; i++) if (p.apply(xs.get(i))) out.add(xs.get(i));
    return frozen(out);
  }

  /** `Array.extract xs start stop`. */
  public static <A> List<A> extract(List<A> xs, BigInteger start, BigInteger stop) {
    int end = clampStop(xs, stop);
    int from = clampStop(xs, start);
    return from >= end ? List.of() : xs.subList(from, end);
  }

  /** `Array.modify xs i f`: out of range leaves the array unchanged. */
  public static <A> List<A> arrayModify(List<A> xs, BigInteger i, Function<A, A> f) {
    if (i.compareTo(BigInteger.valueOf(xs.size())) >= 0) return xs;
    List<A> out = new ArrayList<>(xs);
    out.set(i.intValue(), f.apply(xs.get(i.intValue())));
    return frozen(out);
  }

  /** `xs.getD i d`. */
  public static <A> A arrayGetD(List<A> xs, BigInteger i, A d) {
    return i.compareTo(BigInteger.valueOf(xs.size())) < 0 ? xs.get(i.intValue()) : d;
  }

  /**
   * `List.mergeSort xs le`, the same algorithm as Lean's (so the result is the
   * same even when `le` is not a total preorder): split after `(n + 1) / 2`,
   * merge taking from the left when `le x y`. Stable.
   */
  public static <A> List<A> mergeSort(List<A> xs, BiFunction<A, A, Boolean> le) {
    if (xs.size() < 2) return xs;
    int mid = (xs.size() + 1) / 2;
    List<A> l = mergeSort(xs.subList(0, mid), le);
    List<A> r = mergeSort(xs.subList(mid, xs.size()), le);
    List<A> out = new ArrayList<>(xs.size());
    int i = 0;
    int j = 0;
    while (i < l.size() && j < r.size()) {
      if (le.apply(l.get(i), r.get(j))) out.add(l.get(i++));
      else out.add(r.get(j++));
    }
    while (i < l.size()) out.add(l.get(i++));
    while (j < r.size()) out.add(r.get(j++));
    return frozen(out);
  }

  // `Std.HashMap` with keys of a builtin type (compared with `equals`). An
  // update returns a new unmodifiable map and the argument keeps its entries,
  // as in Lean (see `PMap`).

  /** `HashMap.empty`. */
  public static <K, V> Map<K, V> mapEmpty() {
    return Map.of();
  }

  /** `m.insert k v`. */
  public static <K, V> Map<K, V> mapInsert(Map<K, V> m, K k, V v) {
    return PMap.insert(m, k, v);
  }

  /** `m.insertIfNew k v`. */
  public static <K, V> Map<K, V> mapInsertIfNew(Map<K, V> m, K k, V v) {
    return m.containsKey(k) ? m : mapInsert(m, k, v);
  }

  /** `m[k]?`. */
  public static <K, V> Optional<V> mapGet(Map<K, V> m, K k) {
    return Optional.ofNullable(m.get(k));
  }

  /** `m.getD k d`. */
  public static <K, V> V mapGetD(Map<K, V> m, K k, V d) {
    return m.getOrDefault(k, d);
  }

  /** `m.erase k`. */
  public static <K, V> Map<K, V> mapErase(Map<K, V> m, K k) {
    if (!m.containsKey(k)) return m;
    return PMap.edit(m, (set, del) -> del.accept(k));
  }

  /** `m.alter k f`. */
  public static <K, V> Map<K, V> mapAlter(Map<K, V> m, K k, Function<Optional<V>, Optional<V>> f) {
    Optional<V> v = f.apply(mapGet(m, k));
    return v.isPresent() ? mapInsert(m, k, v.get()) : mapErase(m, k);
  }

  /** `m.modify k f`. */
  public static <K, V> Map<K, V> mapModify(Map<K, V> m, K k, Function<V, V> f) {
    return m.containsKey(k) ? mapInsert(m, k, f.apply(m.get(k))) : m;
  }

  /** `m₁ ∪ m₂`: on a key in both, the value from `m₂`. */
  public static <K, V> Map<K, V> mapUnion(Map<K, V> a, Map<K, V> b) {
    if (b.isEmpty()) return a;
    Set<Map.Entry<K, V>> es = b.entrySet();
    return PMap.edit(a, (set, del) -> {
      for (Map.Entry<K, V> e : es) set.accept(e.getKey(), e.getValue());
    });
  }

  /** `m₁ ∩ m₂`: the entries of `m₁` whose key is in `m₂`. */
  public static <K, V> Map<K, V> mapInter(Map<K, V> a, Map<K, V> b) {
    return mapFilter((k, v) -> b.containsKey(k), a);
  }

  /** `m₁ \ m₂`: the entries of `m₁` whose key is not in `m₂`. */
  public static <K, V> Map<K, V> mapDiff(Map<K, V> a, Map<K, V> b) {
    return mapFilter((k, v) -> !b.containsKey(k), a);
  }

  /** `m.filter f`. */
  public static <K, V> Map<K, V> mapFilter(BiFunction<K, V, Boolean> f, Map<K, V> m) {
    HashMap<K, V> out = new HashMap<>();
    for (Map.Entry<K, V> e : m.entrySet()) if (f.apply(e.getKey(), e.getValue())) out.put(e.getKey(), e.getValue());
    return PMap.of(out);
  }

  /** `m.all f`. */
  public static <K, V> boolean mapAll(Map<K, V> m, BiFunction<K, V, Boolean> f) {
    for (Map.Entry<K, V> e : m.entrySet()) if (!f.apply(e.getKey(), e.getValue())) return false;
    return true;
  }

  /** `m.any f`. */
  public static <K, V> boolean mapAny(Map<K, V> m, BiFunction<K, V, Boolean> f) {
    for (Map.Entry<K, V> e : m.entrySet()) if (f.apply(e.getKey(), e.getValue())) return true;
    return false;
  }

  /** `HashMap.ofList`: on a repeated key, the last value. */
  public static <K, V> Map<K, V> mapOfList(List<Pair<K, V>> kvs) {
    return mapInsertMany(Map.of(), kvs);
  }

  /** `m.insertMany kvs`: on a repeated key, the last value. */
  public static <K, V> Map<K, V> mapInsertMany(Map<K, V> m, List<Pair<K, V>> kvs) {
    if (kvs.isEmpty()) return m;
    return PMap.edit(m, (set, del) -> {
      for (Pair<K, V> kv : kvs) set.accept(kv.fst(), kv.snd());
    });
  }

  // `Std.HashSet α` is a map from `α` to `Unit`.

  /** `s.filter p`. */
  public static <K> Map<K, Unit> setFilter(Function<K, Boolean> p, Map<K, Unit> m) {
    return mapFilter((k, v) -> p.apply(k), m);
  }

  /** `s.all p`. */
  public static <K> boolean setAll(Map<K, Unit> m, Function<K, Boolean> p) {
    for (K k : m.keySet()) if (!p.apply(k)) return false;
    return true;
  }

  /** `s.any p`. */
  public static <K> boolean setAny(Map<K, Unit> m, Function<K, Boolean> p) {
    for (K k : m.keySet()) if (p.apply(k)) return true;
    return false;
  }

  /** `HashSet.ofList xs`. */
  public static <K> Map<K, Unit> setOfList(List<K> xs) {
    return setInsertMany(Map.of(), xs);
  }

  /** `s.insertMany xs`. */
  public static <K> Map<K, Unit> setInsertMany(Map<K, Unit> m, List<K> xs) {
    if (xs.isEmpty()) return m;
    return PMap.edit(m, (set, del) -> {
      for (K x : xs) set.accept(x, Unit.UNIT);
    });
  }

  // The entries in the JDK's order: only used where Lean's order cannot matter.

  /** `m.keys`, `s.toList`. */
  public static <K, V> List<K> mapKeys(Map<K, V> m) {
    return List.copyOf(m.keySet());
  }

  /** `m.toList`. */
  public static <K, V> List<Pair<K, V>> mapToList(Map<K, V> m) {
    return m.entrySet().stream().map(e -> new Pair<>(e.getKey(), e.getValue())).toList();
  }

  /** `m.values`. */
  public static <K, V> List<V> mapValues(Map<K, V> m) {
    return List.copyOf(m.values());
  }

  /** `s₁ == s₂` on sets: the same elements. */
  public static <K> boolean setEq(Map<K, Unit> a, Map<K, Unit> b) {
    return a.keySet().equals(b.keySet());
  }

  /** `s₁ < s₂`: lexicographic by code point ({@code compareTo} compares UTF-16 units). */
  public static boolean stringLt(String a, String b) {
    int i = 0;
    int j = 0;
    while (i < a.length() && j < b.length()) {
      int x = a.codePointAt(i);
      int y = b.codePointAt(j);
      if (x != y) return x < y;
      i += Character.charCount(x);
      j += Character.charCount(y);
    }
    return i >= a.length() && j < b.length();
  }

  /** Code that Lean proved unreachable: {@code throw Rt.unreachable();}. */
  public static IllegalStateException unreachable() {
    return new IllegalStateException("leanto: unreachable code was reached");
  }

  // ---- Float (IEEE-754 binary64, Lean's {@code Float}): a Java {@code double}. ----

  /** The canonical NaN of Lean's `Float` (0x7ff8000000000000): the one NaN
   * every operation produces, whatever the operands' payloads. */
  public static final double CANON_NAN = Double.longBitsToDouble(0x7ff8000000000000L);

  /** {@code Float.ofBits}: the double with the given IEEE-754 bits. A NaN is
   * the canonical one, whatever payload the bits carried (Lean's
   * {@code Float.ofBits} canonicalises it; a non-canonical payload could not
   * exist in Lean, so the hosts' must not either). */
  public static double floatOfBits(long bits) {
    double x = Double.longBitsToDouble(bits);
    return Double.isNaN(x) ? CANON_NAN : x;
  }

  /** `Float.ofBits`, as the codecs' decoder calls it. */
  public static double floatFromBits(long bits) {
    return floatOfBits(bits);
  }

  /** {@code Float.toBits}: the IEEE-754 bits (a NaN's payload kept, as in Lean). */
  public static long floatToBits(double x) {
    return Double.doubleToRawLongBits(x);
  }

  /** {@code Float.toString}: C's {@code %f} — six decimals of the exact binary value,
   * rounding half to even; {@code NaN}, {@code inf}, {@code -inf}, {@code -0.000000} for
   * {@code -0.0}. Java's {@code String.format("%f")} is not correctly rounded to the exact
   * value (it prints {@code 1e30} without its exact digits) and prints {@code Infinity}, so
   * the digits are computed here exactly (the value is {@code M · 2^E} with {@code M < 2^53},
   * so {@code |x|·10^6 = M·5^6·2^(E+6)} is an integer or {@code N / 2^d}, both exact in
   * {@code BigInteger}). */
  public static String floatToString(double x) {
    if (Double.isNaN(x)) return "NaN";
    if (x == Double.POSITIVE_INFINITY) return "inf";
    if (x == Double.NEGATIVE_INFINITY) return "-inf";
    boolean neg = x < 0 || (x == 0 && 1.0 / x < 0);
    double v = Math.abs(x);
    if (v == 0) return neg ? "-0.000000" : "0.000000";
    long b = Double.doubleToRawLongBits(v);
    int e = (int) ((b >>> 52) & 0x7FF);
    long m = b & 0xFFFFFFFFFFFFFL;
    BigInteger M = BigInteger.valueOf(m).add(e == 0 ? BigInteger.ZERO : BigInteger.valueOf(0x10000000000000L));
    long E = e == 0 ? -1074 : e - 1075;
    BigInteger N = M.multiply(BigInteger.valueOf(15625));
    BigInteger q;
    BigInteger two = BigInteger.valueOf(2);
    if (E + 6 >= 0) {
      q = N.shiftLeft((int) (E + 6));
    } else {
      int d = (int) -(E + 6);
      q = N.shiftRight(d);
      BigInteger r = N.and(BigInteger.ONE.shiftLeft(d).subtract(BigInteger.ONE));
      BigInteger t = two.multiply(r);
      int cmp = t.compareTo(BigInteger.ONE.shiftLeft(d));
      if (cmp > 0 || (cmp == 0 && q.testBit(0))) q = q.add(BigInteger.ONE);
    }
    String dig = q.toString();
    while (dig.length() < 7) dig = "0" + dig;
    return (neg ? "-" : "") + dig.substring(0, dig.length() - 6) + "." + dig.substring(dig.length() - 6);
  }

  /** {@code Float.ofNat}, {@code Nat.toFloat}, {@code Float.ofInt}, {@code UInt64.toFloat}…:
   * the nearest double, ties to even; beyond the range, {@code ±Inf}. */
  public static double floatOfNat(BigInteger n) {
    return n.doubleValue();
  }

  public static double floatOfInt(BigInteger n) {
    return n.doubleValue();
  }

  /** {@code UInt64} (a {@code long} holding the unsigned bits): the nearest double,
   * ties to even, as Lean rounds. */
  public static double floatFromUint64(long n) {
    return new BigInteger(Long.toUnsignedString(n)).doubleValue();
  }

  public static double floatFromInt64(BigInteger n) {
    return n.doubleValue();
  }

  public static double floatFromUint32(long n) {
    return n & 0xFFFFFFFFL;
  }

  public static double floatFromInt32(long n) {
    return n;
  }

  public static double floatFromUint16(long n) {
    return n & 0xFFFFL;
  }

  public static double floatFromInt16(long n) {
    return n;
  }

  public static double floatFromUint8(long n) {
    return n & 0xFFL;
  }

  public static double floatFromInt8(long n) {
    return (byte) n;
  }

  /** `Float.toUInt8`…{@code Float.toUInt64}: truncate toward zero; {@code NaN} and
   * negative values become {@code 0}; the range clamps to {@code 2^bits - 1} (Lean's C runtime).
   * The result is a {@code long}: the truncated integer's low bits (a {@code UInt64} of
   * {@code 2^63} or more is a negative {@code long}, as Java's codecs and the other runtimes
   * represent it). */
  public static long floatToUint(double x, int bits) {
    if (Double.isNaN(x) || x <= 0) return 0;
    if ((bits == 64 && x >= 0x1p64) || (bits < 64 && x >= (double) (1L << bits))) {
      return -1L >>> (64 - bits); // 2^bits - 1
    }
    if (bits == 64 && x >= 0x1p63) {
      // the truncated value is 2^63 + (x - 2^63): a negative long
      return (long) (x - 0x1p63) + Long.MIN_VALUE;
    }
    return (long) x;
  }

  public static long floatToUint8(double x) {
    return floatToUint(x, 8);
  }

  public static long floatToUint16(double x) {
    return floatToUint(x, 16);
  }

  public static long floatToUint32(double x) {
    return floatToUint(x, 32);
  }

  public static long floatToUint64(double x) {
    return floatToUint(x, 64);
  }

  /** {@code Float.toInt8}…{@code Float.toInt64}: truncate toward zero; {@code NaN} becomes
   * {@code 0}; the range clamps to {@code ±2^(bits-1)}. */
  public static long floatToInt(double x, int bits) {
    if (Double.isNaN(x)) return 0;
    if (bits == 64) {
      // `Long.MAX` `(long)` casts beyond it are undefined; the representable
      // double nearest above `Long.MAX` is exactly `2^63`
      if (x >= (double) Long.MAX_VALUE) return Long.MAX_VALUE;
      if (x < (double) Long.MIN_VALUE) return Long.MIN_VALUE;
      return (long) x;
    }
    long hi = 1L << (bits - 1);
    if (x >= hi) return hi - 1;
    if (x < -(double) hi) return -hi;
    return (long) x;
  }

  public static long floatToInt8(double x) {
    return floatToInt(x, 8);
  }

  public static long floatToInt16(double x) {
    return floatToInt(x, 16);
  }

  public static long floatToInt32(double x) {
    return floatToInt(x, 32);
  }

  public static long floatToInt64(double x) {
    return floatToInt(x, 64);
  }

  /** {@code Float.ofScientific m s e}: {@code m × 10^e} with the decimal point shifted left
   * when {@code s} ({@code 2.5} is {@code 25, true, 1}), as Lean's fast path; the slow path
   * ({@code m ≥ 2^53} or {@code e > 22}) is a correctly rounded decimal parse, which is what
   * Lean's {@code Float.Model.ofScientific} specifies. */
  public static double floatOfScientific(BigInteger m, boolean s, BigInteger e) {
    if (m.compareTo(BigInteger.ONE.shiftLeft(53)) < 0 && e.compareTo(BigInteger.valueOf(22)) <= 0) {
      double p = Math.pow(10, e.intValue()); // exact for e ≤ 22
      double mv = m.doubleValue();
      return s ? mv / p : mv * p;
    }
    // the slow path: a correctly rounded decimal parse (C `strtod`), which
    // is what Lean's `Float.Model.ofScientific` specifies
    return Double.parseDouble(m.toString() + (s ? "e-" : "e") + e);
  }

  /** {@code Float.round}: nearest integer, half away from zero (C {@code round}); Java's
   * {@code Math.round} rounds half toward {@code +∞} and returns a {@code long}. */
  public static double floatRound(double x) {
    // `|x| ≥ 2^52` is already an integer. Below that, compare the exact
    // fractional part with 0.5: `|x| + 0.5` double-rounds the largest double
    // below 0.5 (`0.49999999999999994 + 0.5` is `1`), where C's `round` is 0.
    // `|x| - floor(|x|)` is exact here (Sterbenz), and `floor(|x|) + 1` is
    // exact for `|x| < 2^52`.
    if (Double.isNaN(x) || Double.isInfinite(x) || x == 0 || Math.abs(x) >= 4503599627370496.0) return canonNaN(x);
    double ax = Math.abs(x);
    double fl = Math.floor(ax);
    return Math.copySign(ax - fl >= 0.5 ? fl + 1 : fl, x);
  }

  /** {@code Float.floor}/{@code ceil}: C's (the value itself for {@code NaN}/{@code ±Inf},
   * a NaN as the canonical one). */
  public static double floatFloor(double x) {
    return canonNaN(Math.floor(x));
  }

  public static double floatCeil(double x) {
    return canonNaN(Math.ceil(x));
  }

  /** {@code Float.abs}/{@code sqrt}/{@code min}/{@code max}: the host's operation,
   * a NaN result as the one canonical NaN (Lean's, whatever the operands' payloads;
   * {@code Math.sqrt}/{@code min}/{@code max} would keep an operand's payload). */
  public static double floatAbs(double x) {
    return canonNaN(Math.abs(x));
  }

  public static double floatSqrt(double x) {
    return canonNaN(Math.sqrt(x));
  }

  public static double floatMin(double a, double b) {
    return canonNaN(Math.min(a, b));
  }

  public static double floatMax(double a, double b) {
    return canonNaN(Math.max(a, b));
  }

  /** {@code Float.neg}: the sign is flipped, except a {@code NaN}, which keeps its
   * canonical bits (Lean's {@code Float} has one {@code NaN}). */
  public static double floatNeg(double x) {
    return Double.isNaN(x) ? Double.NaN : -x;
  }

  private static double canonNaN(double r) {
    return Double.isNaN(r) ? Double.NaN : r;
  }

  /** The arithmetic: a {@code NaN} result is Lean's one canonical {@code NaN},
   * whatever the operands' signs and payloads ({@code nan / -0} would flip its sign). */
  public static double floatAdd(double a, double b) {
    return canonNaN(a + b);
  }

  public static double floatSub(double a, double b) {
    return canonNaN(a - b);
  }

  public static double floatMul(double a, double b) {
    return canonNaN(a * b);
  }

  public static double floatDiv(double a, double b) {
    return canonNaN(a / b);
  }

  /** {@code Float.pow}: C {@code pow}. Java's {@code Math.pow} differs on {@code ±1}
   * with a {@code ±Inf} exponent ({@code Math.pow(±1, ±Inf)} is {@code NaN};
   * C gives {@code 1}) and on {@code 1} with a {@code NaN} exponent
   * ({@code Math.pow(1, NaN)} is {@code NaN}; C gives {@code 1};
   * {@code Math.pow(-1, NaN)} is {@code NaN}, as C). */
  public static double floatPow(double x, double y) {
    if ((x == 1.0 && (Double.isNaN(y) || Double.isInfinite(y))) || (x == -1.0 && Double.isInfinite(y))) return 1.0;
    return canonNaN(Math.pow(x, y));
  }
}
