// leanto runtime for Java. Copied next to generated code by `leanto gen`.
//
// JSON codecs (docs/design.md §3.5): the encoding of the TypeScript codecs and
// of Lean's `Leanto.EncodeJson`, character for character, and the same errors.
// No dependency: `JsonValue.parse` is enough for this encoding.
package leanto.rt;

import java.math.BigDecimal;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.Comparator;
import java.util.List;
import java.util.Map;
import java.util.Optional;

/** The codecs of the builtin types, and helpers for the generated ones. */
public final class Codecs {
  private Codecs() {}

  // Writing JSON

  private static void jsonChar(StringBuilder out, int c) {
    switch (c) {
      case '"' -> out.append("\\\"");
      case '\\' -> out.append("\\\\");
      case '\n' -> out.append("\\n");
      case '\r' -> out.append("\\r");
      case '\t' -> out.append("\\t");
      case '\b' -> out.append("\\b");
      case '\f' -> out.append("\\f");
      default -> {
        if (c < 0x20 || (c >= 0xd800 && c <= 0xdfff)) {
          out.append(String.format("\\u%04x", c));
        } else {
          out.appendCodePoint(c);
        }
      }
    }
  }

  /**
   * A JSON string literal, escaped as {@code JSON.stringify} and Lean's {@code EncodeJson.str}
   * escape it (a lone surrogate as a backslash-u escape).
   */
  public static void str(StringBuilder out, String s) {
    out.append('"');
    for (int i = 0; i < s.length(); ) {
      int c = s.codePointAt(i);
      jsonChar(out, c);
      i += Character.charCount(c);
    }
    out.append('"');
  }

  /** {@code "key":}, starting an object member. */
  public static void key(StringBuilder out, String k) {
    str(out, k);
    out.append(':');
  }

  // Errors

  /** A JSON number as JavaScript's {@code String(number)} writes it. */
  private static String jsNumber(String text) {
    double x = Double.parseDouble(text);
    if (x == 0) return "0";
    if (Double.isInfinite(x)) return x < 0 ? "-Infinity" : "Infinity";
    // the shortest digits that round to x, and the exponent n: x = 0.d1d2… × 10^n
    BigDecimal d = new BigDecimal(Double.toString(Math.abs(x))).stripTrailingZeros();
    String ds = d.unscaledValue().toString();
    int k = ds.length();
    int n = k - d.scale();
    StringBuilder s = new StringBuilder(x < 0 ? "-" : "");
    if (k <= n && n <= 21) {
      s.append(ds).append("0".repeat(n - k));
    } else if (0 < n && n <= 21) {
      s.append(ds, 0, n).append('.').append(ds, n, k);
    } else if (-6 < n && n <= 0) {
      s.append("0.").append("0".repeat(-n)).append(ds);
    } else {
      s.append(ds.charAt(0));
      if (k > 1) s.append('.').append(ds, 1, k);
      s.append('e').append(n - 1 >= 0 ? "+" : "-").append(Math.abs(n - 1));
    }
    return s.toString();
  }

  /** How a decoder's error names a JSON value ({@code null}: a missing one). */
  private static String describe(JsonValue j) {
    if (j == null) return "nothing";
    return switch (j) {
      case JsonValue.Null n -> "null";
      case JsonValue.Bool b -> "the boolean " + b.value();
      case JsonValue.Num n -> "the number " + jsNumber(n.text());
      case JsonValue.Str s -> {
        StringBuilder out = new StringBuilder("the string ");
        String v = s.value();
        str(out, v.length() > 40 ? v.substring(0, 40) + "…" : v);
        yield out.toString();
      }
      case JsonValue.Arr a -> "an array";
      case JsonValue.Obj o -> "an object";
    };
  }

  private static DecodeError expected(String path, String what, JsonValue j) {
    return new DecodeError(path, "expected " + what + ", got " + describe(j));
  }

  /** {@code path} extended by an object key. */
  public static String keyPath(String path, String key) {
    boolean ident = !key.isEmpty();
    for (int i = 0; i < key.length() && ident; i++) {
      char c = key.charAt(i);
      boolean alpha = (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_' || c == '$';
      ident = alpha || (i > 0 && c >= '0' && c <= '9');
    }
    if (ident) return path + "." + key;
    StringBuilder s = new StringBuilder(path).append('[');
    str(s, key);
    return s.append(']').toString();
  }

  /** {@code c}'s value of {@code j}, step {@code step} of the value at {@code path}. */
  private static <T> T decodeAt(Codec<T> c, JsonValue j, String path, String step) {
    try {
      return c.decodeValue(j, path);
    } catch (DecodeError e) {
      throw e.within(step);
    }
  }

  /** {@code c}'s value of {@code j}, element {@code i} of the array at {@code path}. */
  private static <T> T decodeAt(Codec<T> c, JsonValue j, String path, int i) {
    try {
      return c.decodeValue(j, path);
    } catch (DecodeError e) {
      throw e.within("[" + i + "]");
    }
  }

  private static <T> Codec<T> nullable(Codec<T> c) {
    return new Codec<T>() {
      @Override
      public void encodeInto(T v, StringBuilder out) {
        c.encodeInto(v, out);
      }

      @Override
      public T decodeValue(JsonValue j, String path) {
        return c.decodeValue(j, path);
      }

      @Override
      public boolean nullable() {
        return true;
      }
    };
  }

  // Numbers

  /**
   * A string of decimal digits without leading zeros (and an optional {@code -} when {@code
   * signed}, never {@code -0}), as text.
   */
  private static String digits(JsonValue j, String path, String what, boolean signed) {
    if (j instanceof JsonValue.Str(String s)) {
      String d = signed && s.startsWith("-") ? s.substring(1) : s;
      boolean ok = d.equals("0") || (!d.isEmpty() && d.charAt(0) != '0' && d.chars().allMatch(c -> c >= '0' && c <= '9'));
      if (ok && !s.equals("-0")) return s;
    }
    throw expected(path, what + " as a string of decimal digits", j);
  }

  private static void quoted(StringBuilder out, String digits) {
    out.append('"').append(digits).append('"');
  }

  /** Digits {@link #bigOf} converts directly; longer strings are split. */
  private static final int SPLIT = 1024;

  /**
   * {@code new BigInteger(s)}, in subquadratic time: the constructor is quadratic in the number of
   * digits (24 s for a million), so a longer string is split, {@code hi * 10^k + lo}, and {@code
   * multiply} (Karatsuba, Toom-Cook) does the rest.
   */
  static BigInteger bigOf(String s) {
    if (s.length() <= SPLIT) return new BigInteger(s);
    if (s.charAt(0) == '-') return bigOf(s.substring(1)).negate();
    return bigOf(s, 0, s.length(), new HashMap<>());
  }

  private static BigInteger bigOf(String s, int from, int to, Map<Integer, BigInteger> pow10) {
    int n = to - from;
    if (n <= SPLIT) return new BigInteger(s.substring(from, to));
    int k = SPLIT;
    while (2 * k < n) k *= 2;
    BigInteger hi = bigOf(s, from, to - k, pow10);
    BigInteger lo = bigOf(s, to - k, to, pow10);
    return hi.multiply(pow10.computeIfAbsent(k, BigInteger.TEN::pow)).add(lo);
  }

  /** {@code Nat}: a string of decimal digits, {@code "0"} or without leading zeros. */
  public static final Codec<BigInteger> NAT = Codec.of(
      (v, out) -> quoted(out, v.toString()),
      (j, path) -> bigOf(digits(j, path, "a Nat", false)));

  /** {@code Int}: a string of decimal digits with an optional {@code -} (never {@code "-0"}). */
  public static final Codec<BigInteger> INT = Codec.of(
      (v, out) -> quoted(out, v.toString()),
      (j, path) -> bigOf(digits(j, path, "an Int", true)));

  /**
   * {@code UInt8}…{@code UInt64}: like {@code Nat}, below {@code 2^bits}; a {@code long} holding
   * the value ({@code UInt64}: its bit pattern).
   */
  public static Codec<Long> uint(int bits) {
    BigInteger bound = BigInteger.ONE.shiftLeft(bits);
    return Codec.of(
        (v, out) -> quoted(out, Long.toUnsignedString(v)),
        (j, path) -> {
          String s = digits(j, path, "a UInt" + bits, false);
          // more than 20 digits is out of range (and not worth converting)
          if (s.length() > 20 || new BigInteger(s).compareTo(bound) >= 0) throw new DecodeError(path, s + " is out of range for UInt" + bits);
          return Long.parseUnsignedLong(s);
        });
  }

  /**
   * {@code Int8}…{@code Int64}: a string of decimal digits, an optional {@code -}
   * (never {@code "-0"}), in {@code [-2^(bits-1), 2^(bits-1)-1]}; a {@code long}
   * holding the signed value (sign-extended for the narrow widths).
   */
  public static Codec<Long> sint(int bits) {
    BigInteger lo = BigInteger.ONE.shiftLeft(bits - 1).negate();
    BigInteger hi = BigInteger.ONE.shiftLeft(bits - 1).subtract(BigInteger.ONE);
    return Codec.of(
        (v, out) -> quoted(out, Long.toString(v)),
        (j, path) -> {
          String s = digits(j, path, "an Int" + bits, true);
          BigInteger n = new BigInteger(s);
          if (n.compareTo(lo) < 0 || n.compareTo(hi) > 0)
            throw new DecodeError(path, s + " is out of range for Int" + bits);
          return n.longValue();
        });
  }

  /** {@code Fin n}: a {@code Nat} below {@code n} (given as decimal digits). */
  public static Codec<BigInteger> fin(String bound) {
    BigInteger n = new BigInteger(bound);
    return Codec.of(
        (v, out) -> quoted(out, v.toString()),
        (j, path) -> {
          String s = digits(j, path, "a Nat", false);
          BigInteger v = new BigInteger(s);
          if (v.compareTo(n) >= 0) throw new DecodeError(path, s + " is out of range for Fin " + bound);
          return v;
        });
  }

  /** A JSON number that is a whole number of magnitude at most 2^53 - 1. */
  private static Optional<Long> safeInteger(JsonValue j) {
    if (!(j instanceof JsonValue.Num(String text))) return Optional.empty();
    double x = Double.parseDouble(text);
    if (x != Math.rint(x) || Math.abs(x) > Rt.MAX53) return Optional.empty();
    return Optional.of((long) x);
  }

  /** {@code Nat53}: a JSON number. */
  public static final Codec<Long> NAT53 = Codec.of(
      (v, out) -> out.append(v.longValue()),
      (j, path) -> {
        Optional<Long> n = safeInteger(j);
        if (n.isEmpty() || n.get() < 0) throw expected(path, "a Nat53 (a whole number from 0 to 2^53 - 1)", j);
        return n.get();
      });

  /** {@code Int53}: a JSON number. */
  public static final Codec<Long> INT53 = Codec.of(
      (v, out) -> out.append(v.longValue()),
      (j, path) -> safeInteger(j).orElseThrow(() ->
          expected(path, "an Int53 (a whole number of magnitude below 2^53)", j)));

  // Other scalars

  /** {@code Bool}: {@code true} or {@code false}. */
  public static final Codec<Boolean> BOOL = Codec.of(
      (v, out) -> out.append(v.booleanValue()),
      (j, path) -> {
        if (j instanceof JsonValue.Bool(boolean b)) return b;
        throw expected(path, "a boolean", j);
      });

  private static boolean hasLoneSurrogate(String s) {
    for (int i = 0; i < s.length(); i++) {
      char c = s.charAt(i);
      if (Character.isHighSurrogate(c) && i + 1 < s.length() && Character.isLowSurrogate(s.charAt(i + 1))) {
        i++;
      } else if (Character.isSurrogate(c)) {
        return true;
      }
    }
    return false;
  }

  /** Lean strings are Unicode scalar values: a lone surrogate is rejected. */
  public static final Codec<String> STRING = Codec.of(
      (v, out) -> str(out, v),
      (j, path) -> {
        if (!(j instanceof JsonValue.Str(String s))) throw expected(path, "a string", j);
        if (hasLoneSurrogate(s)) throw new DecodeError(path, "a string with a lone surrogate is not a Lean String");
        return s;
      });

  /** {@code Char} (a code point): a string of exactly one code point (not a surrogate). */
  public static final Codec<Integer> CHAR = Codec.of(
      (v, out) -> {
        out.append('"');
        jsonChar(out, v);
        out.append('"');
      },
      (j, path) -> {
        if (j instanceof JsonValue.Str(String s) && !s.isEmpty()) {
          int c = s.codePointAt(0);
          if (Character.charCount(c) == s.length() && !(c >= 0xd800 && c <= 0xdfff)) return c;
        }
        throw expected(path, "a Char (a string of one code point)", j);
      });

  /** {@code Unit}: {@code null}. */
  public static final Codec<Unit> UNIT = nullable(Codec.of(
      (v, out) -> out.append("null"),
      (j, path) -> {
        if (j instanceof JsonValue.Null) return Unit.UNIT;
        throw expected(path, "null (Unit)", j);
      }));

  /**
   * {@code Float} (a {@code double}): its IEEE-754 bits as a string of 16 hex digits, {@code
   * "0x…"} (docs/design.md §3.5), so every value round-trips exactly ({@code -0.0}, {@code ±Inf},
   * a NaN's bits, subnormals). NaN is preserved bit for bit ({@code doubleToRawLongBits}).
   */
  public static final Codec<Double> FLOAT = Codec.of(
      (v, out) -> {
        out.append('"').append("0x").append(String.format("%016x", Rt.floatToBits(v))).append('"');
      },
      (j, path) -> {
        if (j instanceof JsonValue.Str(String s) && s.length() == 18 && s.startsWith("0x")) {
          long bits = 0;
          for (int i = 2; i < 18; i++) {
            int d = Character.digit(s.charAt(i), 16);
            if (d < 0) throw expected(path, "a Float (its IEEE-754 bits as \"0x\" and 16 hex digits)", j);
            bits = (bits << 4) | d;
          }
          return Rt.floatFromBits(bits);
        }
        throw expected(path, "a Float (its IEEE-754 bits as \"0x\" and 16 hex digits)", j);
      });

  // Containers

  /** {@code List α} / {@code Array α}: a JSON array. */
  public static <A> Codec<List<A>> list(Codec<A> a) {
    return Codec.of(
        (v, out) -> {
          out.append('[');
          for (int i = 0; i < v.size(); i++) {
            if (i > 0) out.append(',');
            a.encodeInto(v.get(i), out);
          }
          out.append(']');
        },
        (j, path) -> {
          if (!(j instanceof JsonValue.Arr(List<JsonValue> xs))) throw expected(path, "an array", j);
          List<A> out = new ArrayList<>(xs.size());
          for (int i = 0; i < xs.size(); i++) out.add(decodeAt(a, xs.get(i), path, i));
          return Rt.frozen(out);
        });
  }

  /** {@code Vector α n}: a JSON array of exactly {@code n} elements. */
  public static <A> Codec<List<A>> vector(Codec<A> a, long n) {
    Codec<List<A>> list = list(a);
    return Codec.of(
        list::encodeInto,
        (j, path) -> {
          if (j instanceof JsonValue.Arr(List<JsonValue> xs) && xs.size() != n) {
            throw new DecodeError(path, "expected a Vector of " + n + " elements, got an array of " + xs.size());
          }
          return list.decodeValue(j, path);
        });
  }

  /**
   * {@code Option α}: {@code null} for {@code none}; {@code some v} is {@code v}, or {@code
   * {"some": v}} when {@code v}'s own encoding can be {@code null} ({@code Option (Option α)},
   * {@code Option Unit}).
   */
  public static <A> Codec<Optional<A>> option(Codec<A> a) {
    boolean boxed = a.nullable();
    return nullable(Codec.of(
        (v, out) -> {
          if (v.isEmpty()) {
            out.append("null");
          } else if (boxed) {
            out.append('{');
            key(out, "some");
            a.encodeInto(v.get(), out);
            out.append('}');
          } else {
            a.encodeInto(v.get(), out);
          }
        },
        (j, path) -> {
          if (j instanceof JsonValue.Null) return Optional.empty();
          if (!boxed) return Optional.of(a.decodeValue(j, path));
          Map<String, JsonValue> o = decodeObject(j, path, "null or {\"some\": ...}");
          return Optional.of(decodeField(o, path, "some", a));
        }));
  }

  /** {@code Except ε α}: {@code {"ok": v}} or {@code {"error": e}}. */
  public static <E, A> Codec<Result<E, A>> except(Codec<E> e, Codec<A> a) {
    String what = "{\"ok\": ...} or {\"error\": ...}";
    return Codec.of(
        (v, out) -> {
          out.append('{');
          switch (v) {
            case Result.Ok<E, A> ok -> {
              key(out, "ok");
              a.encodeInto(ok.value(), out);
            }
            case Result.Err<E, A> err -> {
              key(out, "error");
              e.encodeInto(err.error(), out);
            }
          }
          out.append('}');
        },
        (j, path) -> {
          Map<String, JsonValue> o = decodeObject(j, path, what);
          // exactly one of the two (docs/design.md §3.5)
          if (o.containsKey("ok") && o.containsKey("error")) throw expected(path, what, j);
          if (o.containsKey("ok")) return new Result.Ok<E, A>(decodeAt(a, o.get("ok"), path, ".ok"));
          if (o.containsKey("error")) return new Result.Err<E, A>(decodeAt(e, o.get("error"), path, ".error"));
          throw expected(path, what, j);
        });
  }

  /** {@code α × β}: a 2-element array. */
  public static <A, B> Codec<Pair<A, B>> prod(Codec<A> a, Codec<B> b) {
    return Codec.of(
        (v, out) -> {
          out.append('[');
          a.encodeInto(v.fst(), out);
          out.append(',');
          b.encodeInto(v.snd(), out);
          out.append(']');
        },
        (j, path) -> {
          if (j instanceof JsonValue.Arr(List<JsonValue> xs) && xs.size() == 2) {
            A x = decodeAt(a, xs.get(0), path, 0);
            return new Pair<>(x, decodeAt(b, xs.get(1), path, 1));
          }
          throw expected(path, "a pair (an array of 2 elements)", j);
        });
  }

  /** Code point order (not UTF-16 unit order, which puts U+10000 before U+E000). */
  private static int compareCodePoints(String x, String y) {
    int i = 0;
    int k = 0;
    while (i < x.length() && k < y.length()) {
      int a = x.codePointAt(i);
      int b = y.codePointAt(k);
      if (a != b) return Integer.compare(a, b);
      i += Character.charCount(a);
      k += Character.charCount(b);
    }
    return Boolean.compare(i < x.length(), k < y.length());
  }

  /**
   * {@code Std.HashMap κ ν}: an array of {@code [key, value]} pairs, sorted by the JSON text of the
   * key (code point order), so equal maps give equal text. Duplicate keys are rejected.
   */
  public static <K, V> Codec<Map<K, V>> map(Codec<K> k, Codec<V> v) {
    return Codec.of(
        (m, out) -> {
          List<String[]> es = new ArrayList<>(m.size());
          for (Map.Entry<K, V> e : m.entrySet()) es.add(new String[] {k.encode(e.getKey()), v.encode(e.getValue())});
          es.sort((x, y) -> compareCodePoints(x[0], y[0]));
          out.append('[');
          for (int i = 0; i < es.size(); i++) {
            if (i > 0) out.append(',');
            out.append('[').append(es.get(i)[0]).append(',').append(es.get(i)[1]).append(']');
          }
          out.append(']');
        },
        (j, path) -> {
          if (!(j instanceof JsonValue.Arr(List<JsonValue> es))) throw expected(path, "an array of [key, value] pairs", j);
          HashMap<K, V> m = new HashMap<>();
          for (int i = 0; i < es.size(); i++) {
            if (!(es.get(i) instanceof JsonValue.Arr(List<JsonValue> kv) && kv.size() == 2)) {
              throw expected(path, "a [key, value] pair", es.get(i)).within("[" + i + "]");
            }
            try {
              K x = decodeAt(k, kv.get(0), path, 0);
              m.put(x, decodeAt(v, kv.get(1), path, 1));
            } catch (DecodeError e) {
              throw e.within("[" + i + "]");
            }
          }
          if (m.size() != es.size()) throw new DecodeError(path, "duplicate key in a map");
          return PMap.of(m);
        });
  }

  /**
   * {@code Std.TreeMap κ ν}: an array of {@code [key, value]} pairs in key order, whose keys must be
   * strictly increasing (docs/design.md §3.3.1). {@code kind} names the key type ({@link
   * TreeMap#empty}).
   */
  public static <K, V> Codec<TreeMap<K, V>> treeMap(String kind, Codec<K> k, Codec<V> v) {
    return Codec.of(
        (m, out) -> {
          out.append('[');
          boolean first = true;
          for (Pair<K, V> kv : TreeMap.toList(m)) {
            if (!first) out.append(',');
            first = false;
            out.append('[').append(k.encode(kv.fst())).append(',').append(v.encode(kv.snd())).append(']');
          }
          out.append(']');
        },
        (j, path) -> {
          if (!(j instanceof JsonValue.Arr(List<JsonValue> es))) throw expected(path, "an array of [key, value] pairs", j);
          List<Pair<K, V>> kvs = new ArrayList<>(es.size());
          for (int i = 0; i < es.size(); i++) {
            if (!(es.get(i) instanceof JsonValue.Arr(List<JsonValue> kv) && kv.size() == 2)) {
              throw expected(path, "a [key, value] pair", es.get(i)).within("[" + i + "]");
            }
            try {
              kvs.add(new Pair<>(decodeAt(k, kv.get(0), path, 0), decodeAt(v, kv.get(1), path, 1)));
            } catch (DecodeError e) {
              throw e.within("[" + i + "]");
            }
          }
          return increasing(kind, kvs, path);
        });
  }

  /** {@code Std.TreeSet α}: an array of the elements in key order (strictly increasing on decode). */
  public static <K> Codec<TreeMap<K, Unit>> treeSet(String kind, Codec<K> k) {
    return Codec.of(
        (m, out) -> {
          out.append('[');
          boolean first = true;
          for (K x : TreeMap.keys(m)) {
            if (!first) out.append(',');
            first = false;
            out.append(k.encode(x));
          }
          out.append(']');
        },
        (j, path) -> {
          if (!(j instanceof JsonValue.Arr(List<JsonValue> es))) throw expected(path, "an array (a set)", j);
          List<Pair<K, Unit>> kvs = new ArrayList<>(es.size());
          for (int i = 0; i < es.size(); i++) kvs.add(new Pair<>(decodeAt(k, es.get(i), path, i), Unit.UNIT));
          return increasing(kind, kvs, path);
        });
  }

  /** The map of the decoded pairs, which must have strictly increasing keys (§3.3.1). */
  private static <K, V> TreeMap<K, V> increasing(String kind, List<Pair<K, V>> kvs, String path) {
    Comparator<K> cmp = TreeMap.comparatorOf(kind);
    for (int i = 1; i < kvs.size(); i++) {
      if (cmp.compare(kvs.get(i - 1).fst(), kvs.get(i).fst()) >= 0) {
        throw new DecodeError(path + "[" + i + "]", "keys must be strictly increasing: this key is not after the one before it");
      }
    }
    return TreeMap.of(kind, kvs);
  }

  /**
   * {@code Std.HashSet α} (a map to {@code Unit}): an array of the elements, sorted by their JSON
   * text. Duplicates are rejected.
   */
  public static <K> Codec<Map<K, Unit>> set(Codec<K> k) {
    return Codec.of(
        (m, out) -> {
          List<String> es = new ArrayList<>(m.size());
          for (K x : m.keySet()) es.add(k.encode(x));
          es.sort(Codecs::compareCodePoints);
          out.append('[').append(String.join(",", es)).append(']');
        },
        (j, path) -> {
          if (!(j instanceof JsonValue.Arr(List<JsonValue> es))) throw expected(path, "an array (a set)", j);
          HashMap<K, Unit> m = new HashMap<>();
          for (int i = 0; i < es.size(); i++) m.put(decodeAt(k, es.get(i), path, i), Unit.UNIT);
          if (m.size() != es.size()) throw new DecodeError(path, "duplicate element in a set");
          return PMap.of(m);
        });
  }

  // Helpers for the generated codecs of structures and unions

  /** {@code j} as a JSON object: its members. */
  public static Map<String, JsonValue> decodeObject(JsonValue j, String path, String what) {
    if (j instanceof JsonValue.Obj(Map<String, JsonValue> o)) return o;
    throw expected(path, what, j);
  }

  /**
   * Member {@code key} of object {@code o} (at {@code path}), decoded; a missing member is an
   * error. Members the type does not have are ignored.
   */
  public static <T> T decodeField(Map<String, JsonValue> o, String path, String key, Codec<T> c) {
    JsonValue v = o.get(key);
    if (v == null) throw new DecodeError(path, "missing field \"" + key + "\"");
    try {
      return c.decodeValue(v, path);
    } catch (DecodeError e) {
      throw e.within(keyPath("", key));
    }
  }

  private static String constructors(String type, String[] tags) {
    StringBuilder s = new StringBuilder("a constructor of ").append(type).append(" (");
    for (int i = 0; i < tags.length; i++) {
      if (i > 0) s.append(", ");
      str(s, tags[i]);
    }
    return s.append(')').toString();
  }

  private static int indexOf(JsonValue j, String[] tags) {
    if (j instanceof JsonValue.Str(String s)) {
      for (int i = 0; i < tags.length; i++) if (tags[i].equals(s)) return i;
    }
    return -1;
  }

  /** The {@code "tag"} of a union value: the index of one of {@code tags}. */
  public static int decodeTag(Map<String, JsonValue> o, String path, String type, String... tags) {
    JsonValue t = o.get("tag");
    int i = indexOf(t, tags);
    if (i < 0) throw expected(path, constructors(type, tags), t).within(".tag");
    return i;
  }

  /** A value of an enum-like inductive: the index of one of the constructor names {@code tags}. */
  public static int decodeEnum(JsonValue j, String path, String type, String... tags) {
    int i = indexOf(j, tags);
    if (i < 0) throw expected(path, constructors(type, tags), j);
    return i;
  }
}
