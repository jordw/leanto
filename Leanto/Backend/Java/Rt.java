package leanto;

import java.math.BigInteger;
import java.util.AbstractList;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Iterator;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.RandomAccess;
import java.util.function.Predicate;

/**
 * What generated Java calls.
 *
 * <p>`javaop` (Leanto/Backend/Java/JavaOps.lean) says what each function does, and is proved equal to the operation
 * of Leanto/Core/Core.lean.
 */
public final class Rt {
  private Rt() {}

  /** A list that is not empty; `null` is the empty list. */
  public record List<A>(A head, List<A> tail) implements Iterable<A> {
    /** The elements as a list. */
    @SafeVarargs
    @SuppressWarnings("varargs")
    public static <A> List<A> of(A... xs) {
      return copyOf(Arrays.asList(xs));
    }

    /** The elements of `xs` as a list. */
    public static <A> List<A> copyOf(Collection<? extends A> xs) {
      return listOf(Array.copyOf(xs));
    }

    @Override
    public Iterator<A> iterator() {
      return new Iterator<>() {
        private List<A> rest = List.this;

        @Override
        public boolean hasNext() {
          return rest != null;
        }

        @Override
        public A next() {
          if (rest == null) throw new NoSuchElementException();
          A x = rest.head;
          rest = rest.tail;
          return x;
        }
      };
    }

    // A record's own versions would call themselves once for each element.
    @Override
    public boolean equals(Object o) {
      if (!(o instanceof List<?> b)) return false;
      List<?> a = this;
      for (; a != null && b != null; a = a.tail, b = b.tail) {
        if (a == b) return true;
        if (!Objects.equals(a.head, b.head)) return false;
      }
      return a == b;
    }

    @Override
    public int hashCode() {
      int h = 1;
      for (A x : this) h = 31 * h + Objects.hashCode(x);
      return h;
    }

    @Override
    public String toString() {
      return array(this).toString();
    }
  }

  /** An array that never changes. */
  public static final class Array<A> extends AbstractList<A> implements RandomAccess {
    private final Object[] xs;

    private Array(Object[] xs) {
      this.xs = xs;
    }

    @SafeVarargs
    @SuppressWarnings("varargs")
    public static <A> Array<A> of(A... xs) {
      return new Array<>(Arrays.copyOf(xs, xs.length, Object[].class));
    }

    /** The elements of `xs`, as they are now; an array is never changed, so it is not copied. */
    @SuppressWarnings("unchecked")
    public static <A> Array<A> copyOf(Collection<? extends A> xs) {
      if (xs instanceof Array<?> a) return (Array<A>) a;
      return new Array<>(Arrays.copyOf(xs.toArray(), xs.size(), Object[].class));
    }

    @Override
    @SuppressWarnings("unchecked")
    public A get(int i) {
      return (A) xs[i];
    }

    @Override
    public int size() {
      return xs.length;
    }
  }

  public record Pair<A, B>(A first, B second) {}

  /** An optional value that is there, when the value itself can be `null`. */
  public record Some<A>(A val) {}

  /** A map that is not empty, a balanced tree; `null` is the empty map. */
  public static final class Map<K, V> {
    private final BigInteger size;
    private final K key;
    private final V val;
    private final Map<K, V> left;
    private final Map<K, V> right;

    /** What `badMap` remembers, which is no part of the value (and why this is no record). */
    private String passed;

    public Map(BigInteger size, K key, V val, Map<K, V> left, Map<K, V> right) {
      this.size = size;
      this.key = key;
      this.val = val;
      this.left = left;
      this.right = right;
    }

    public BigInteger size() {
      return size;
    }

    public K key() {
      return key;
    }

    public V val() {
      return val;
    }

    public Map<K, V> left() {
      return left;
    }

    public Map<K, V> right() {
      return right;
    }

    @Override
    public boolean equals(Object o) {
      return this == o
          || (o instanceof Map<?, ?> m
              && Objects.equals(size, m.size)
              && Objects.equals(key, m.key)
              && Objects.equals(val, m.val)
              && Objects.equals(left, m.left)
              && Objects.equals(right, m.right));
    }

    @Override
    public int hashCode() {
      return Objects.hash(size, key, val, left, right);
    }

    @Override
    public String toString() {
      return "Map[size=" + size + ", key=" + key + ", val=" + val + ", left=" + left + ", right=" + right + "]";
    }
  }

  /** A set: a map's keys, in order. */
  public record Set<A>(Map<A, Boolean> tree) {}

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

  public static BigInteger intToNat(BigInteger a) {
    return a.signum() < 0 ? BigInteger.ZERO : a;
  }

  private static final BigInteger TWO_64 = BigInteger.ONE.shiftLeft(64);

  /** The number that the 64 bits of `a` are, without a sign. */
  public static BigInteger ofU64(long a) {
    BigInteger n = BigInteger.valueOf(a);
    return a < 0 ? n.add(TWO_64) : n;
  }

  /** Not a character: the character 0. */
  public static int charOfNat(BigInteger n) {
    if (n.bitLength() > 21) return 0;
    int c = n.intValue();
    return isChar(c) ? c : 0;
  }

  private static boolean isChar(int c) {
    return (0 <= c && c < 0xD800) || (0xDFFF < c && c <= 0x10FFFF);
  }

  /** `a < b`, character by character; `compareTo` would go by UTF-16 units. */
  public static boolean strLt(String a, String b) {
    int i = 0;
    int j = 0;
    while (i < a.length() && j < b.length()) {
      int c = a.codePointAt(i);
      int d = b.codePointAt(j);
      if (c != d) return c < d;
      i += Character.charCount(c);
      j += Character.charCount(d);
    }
    return i >= a.length() && j < b.length();
  }

  /** A string's characters. */
  public static List<Integer> chars(String s) {
    List<Integer> r = null;
    int c;
    for (int i = s.length(); i > 0; i -= Character.charCount(c)) {
      c = s.codePointBefore(i);
      r = new List<>(c, r);
    }
    return r;
  }

  public static String string(List<Integer> l) {
    StringBuilder b = new StringBuilder();
    for (; l != null; l = l.tail) b.appendCodePoint(l.head);
    return b.toString();
  }

  public static <A> Array<A> empty() {
    return new Array<>(new Object[0]);
  }

  public static <A> Array<A> set(Array<A> xs, BigInteger i, A x) {
    Object[] r = xs.xs.clone();
    r[i.intValue()] = x;
    return new Array<>(r);
  }

  public static <A> Array<A> push(Array<A> xs, A x) {
    Object[] r = Arrays.copyOf(xs.xs, xs.xs.length + 1);
    r[xs.xs.length] = x;
    return new Array<>(r);
  }

  public static <A> Array<A> append(Array<A> xs, Array<A> ys) {
    Object[] r = Arrays.copyOf(xs.xs, xs.xs.length + ys.xs.length);
    System.arraycopy(ys.xs, 0, r, xs.xs.length, ys.xs.length);
    return new Array<>(r);
  }

  /** From `i` up to `j`, or to the end. */
  public static <A> Array<A> slice(Array<A> xs, BigInteger i, BigInteger j) {
    int n = xs.xs.length;
    int b = index(j, n);
    return new Array<>(Arrays.copyOfRange(xs.xs, Math.min(index(i, n), b), b));
  }

  private static int index(BigInteger i, int n) {
    return i.bitLength() < 32 ? Math.min(i.intValue(), n) : n;
  }

  /** A list as an array. */
  public static <A> Array<A> array(List<A> l) {
    int n = 0;
    for (List<A> t = l; t != null; t = t.tail) n++;
    Object[] r = new Object[n];
    n = 0;
    for (; l != null; l = l.tail) r[n++] = l.head;
    return new Array<>(r);
  }

  /** An array as a list. */
  public static <A> List<A> listOf(Array<A> xs) {
    List<A> r = null;
    for (int i = xs.size() - 1; i >= 0; i--) r = new List<>(xs.get(i), r);
    return r;
  }

  public static <A> List<A> reverse(List<A> l) {
    return reverseOnto(l, null);
  }

  /** `l` backwards, then `rest`. */
  public static <A> List<A> reverseOnto(List<A> l, List<A> rest) {
    for (; l != null; l = l.tail) rest = new List<>(l.head, rest);
    return rest;
  }

  // Checks of what other code passes in: whether `x` is not what it should be.

  public static boolean badNat(BigInteger x) {
    return x == null || x.signum() < 0;
  }

  public static boolean badChar(Integer x) {
    return x == null || !isChar(x);
  }

  /** `null`, or a string with half of a surrogate pair. */
  public static boolean badString(String x) {
    if (x == null) return true;
    for (int i = 0; i < x.length(); i++) {
      char c = x.charAt(i);
      if (!Character.isSurrogate(c)) continue;
      if (!Character.isHighSurrogate(c) || ++i == x.length() || !Character.isLowSurrogate(x.charAt(i))) return true;
    }
    return false;
  }

  public static <A> boolean badArray(Array<A> xs, Predicate<A> bad) {
    if (xs == null) return true;
    for (int i = 0; i < xs.size(); i++) if (bad.test(xs.get(i))) return true;
    return false;
  }

  public static <A> boolean badList(List<A> l, Predicate<A> bad) {
    for (; l != null; l = l.tail) if (bad.test(l.head)) return true;
    return false;
  }

  /**
   * Not a map, each node of which `bad` lets pass. One that has passed as `type`, with all below it, isn't looked at
   * again: a map that differs from another in an entry has most of its nodes.
   */
  public static <K, V> boolean badMap(Map<K, V> x, Predicate<Map<K, V>> bad, String type) {
    if (x == null || type.equals(x.passed)) return false;
    java.util.ArrayList<Map<K, V>> nodes = new java.util.ArrayList<>();
    nodes.add(x);
    for (int i = 0; i < nodes.size(); i++) {
      Map<K, V> n = nodes.get(i);
      if (bad.test(n)) return true;
      if (n.left != null && !type.equals(n.left.passed)) nodes.add(n.left);
      if (n.right != null && !type.equals(n.right.passed)) nodes.add(n.right);
    }
    // only now: one below may have been bad
    for (Map<K, V> n : nodes) n.passed = type;
    return false;
  }

  public static IllegalArgumentException refused(String place, String want, Object x) {
    String s = String.valueOf(x);
    return new IllegalArgumentException(
        place + ": expected " + want + ", got " + (s.length() > 80 ? s.substring(0, 80) + "..." : s));
  }

  /** What a host function returned, refused where it is not of the type it should be. */
  public static <A> A hostResult(A v, Predicate<A> bad, String want) {
    if (bad.test(v)) throw refused("a callback's result", want, v);
    return v;
  }
}
