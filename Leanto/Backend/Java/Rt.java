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
  public record Map<K, V>(BigInteger size, K key, V val, Map<K, V> left, Map<K, V> right) {}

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
    return 0 <= c && c < 0xD800 || 0xDFFF < c && c <= 0x10FFFF;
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

  /** The pieces of JSON text (Leanto/Core/JsonText.lean); {@code ["!"]} if a string is malformed. */
  public static List<String> jsonTokens(String text) {
    ArrayList<String> out = new ArrayList<>();
    int n = text.length();
    for (int i = 0; i < n; ) {
      char c = text.charAt(i);
      if (c == '"') {
        int j = i + 1;
        while (j < n && (c = text.charAt(j)) != '"' && c != '\\' && c >= ' ') j++;
        out.add("\"");
        if (j < n && c == '"') {
          out.add(text.substring(i + 1, j));
        } else {
          StringBuilder b = new StringBuilder().append(text, i + 1, j);
          j = jsonString(text, j, b);
          if (j < 0) return new List<>("!", null);
          out.add(b.toString());
        }
        i = j + 1;
      } else if (c == ' ' || c == '\n' || c == '\r' || c == '\t') {
        i++;
      } else {
        int j = i + 1;
        if (",:{}[]".indexOf(c) < 0) while (j < n && ",:{}[]\" \n\r\t".indexOf(text.charAt(j)) < 0) j++;
        out.add(text.substring(i, j));
        i = j;
      }
    }
    List<String> r = null;
    for (int i = out.size() - 1; i >= 0; i--) r = new List<>(out.get(i), r);
    return r;
  }

  /** Reads the rest of a string from {@code i} into {@code b}: where its last quote is, or -1. */
  private static int jsonString(String text, int i, StringBuilder b) {
    for (int n = text.length(); i < n; i++) {
      char c = text.charAt(i);
      if (c == '"') return i;
      if (c < ' ') return -1;
      if (c != '\\') {
        b.append(c);
        continue;
      }
      if (++i == n) return -1;
      c = text.charAt(i);
      int k = "\"\\/ntrbf".indexOf(c);
      if (k >= 0) {
        b.append("\"\\/\n\t\r\b\f".charAt(k));
        continue;
      }
      if (c != 'u') return -1;
      int h = hex4(text, i + 1);
      i += 4;
      if (h < 0 || Character.isLowSurrogate((char) h)) return -1;
      b.append((char) h);
      if (Character.isHighSurrogate((char) h)) {
        if (!text.startsWith("\\u", i + 1)) return -1;
        int l = hex4(text, i + 3);
        if (l < 0 || !Character.isLowSurrogate((char) l)) return -1;
        b.append((char) l);
        i += 6;
      }
    }
    return -1;
  }

  private static int hex4(String text, int i) {
    if (i + 4 > text.length()) return -1;
    int r = 0;
    for (int j = i; j < i + 4; j++) {
      char c = text.charAt(j);
      int d = c < 128 ? Character.digit(c, 16) : -1;
      if (d < 0) return -1;
      r = 16 * r + d;
    }
    return r;
  }

  public static String jsonQuote(String s) {
    StringBuilder b = new StringBuilder(s.length() + 2).append('"');
    for (int i = 0; i < s.length(); i++) {
      char c = s.charAt(i);
      int k = "\"\\\n\t\r\b\f".indexOf(c);
      if (k >= 0) b.append('\\').append("\"\\ntrbf".charAt(k));
      else if (c < ' ') b.append(c < 16 ? "\\u000" : "\\u00").append(Integer.toHexString(c));
      else b.append(c);
    }
    return b.append('"').toString();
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
