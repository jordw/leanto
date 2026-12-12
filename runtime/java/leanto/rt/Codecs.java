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
        throw expected(path, "null", j);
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
          Map<String, JsonValue> o = decodeObject(j, path, "an object {\"some\": ...}");
          return Optional.of(decodeField(o, path, "some", a));
        }));
  }

  /** {@code Except ε α}: {@code {"ok": v}} or {@code {"error": e}}. */
  public static <E, A> Codec<Result<E, A>> except(Codec<E> e, Codec<A> a) {
    String what = "an object {\"ok\": ...} or {\"error\": ...}";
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
        // `[i]` is a step below `path`: the enclosing fields are added after it
        // as the error leaves them, so it must not be part of the base path
        throw new DecodeError(path, "keys must be strictly increasing: this key is not after the one before it")
            .within("[" + i + "]");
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

// @api-json: the API JSON helpers (docs/proposals/api-json.md). Written only by
// `--json api`: the canonical runtime is the text before this marker line, and
// the class's closing brace is the file's last line.

// The API encoding differs from the canonical one in four ways. UInt8, UInt16
// and UInt32 are JSON numbers. Nat53 and Int53 are decided on the exact text of
// their number: a number is an integer when its value is one (4.0, 4e0, 40e-1
// are 4), and a number that is not is refused with no double involved. A
// Std.HashMap String is an object whose keys are sorted by code point: Java's
// String order compares UTF-16 units, which puts U+10000 before U+E000, so
// compareCodePoints (above) is used. A repeated key keeps its last value, where
// the canonical parser rejects it. Everything else is the canonical codec over
// the API leaves.

/** The API codec of {@code UInt8}, {@code UInt16} or {@code UInt32} ({@code bits}): a JSON number below {@code 2^bits}. */
public static Codec<Long> apiUint(int bits) {
  long top = (1L << bits) - 1;
  String what = "a UInt" + bits + " (an integer from 0 to " + top + ")";
  return Codec.of(
      (v, out) -> out.append(Long.toUnsignedString(v)),
      (j, path) -> apiInt(j, path, what, 0, top));
}

/** {@code Nat53} in the API encoding: a JSON number, decided exactly. */
public static final Codec<Long> API_NAT53 = Codec.of(
    (v, out) -> out.append(v.longValue()),
    (j, path) -> apiInt(j, path, "a Nat53 (an integer from 0 to 2^53 - 1)", 0, 9007199254740991L));

/** {@code Int53} in the API encoding: a JSON number, decided exactly. */
public static final Codec<Long> API_INT53 = Codec.of(
    (v, out) -> out.append(v.longValue()),
    (j, path) -> apiInt(j, path, "an Int53 (an integer from -(2^53 - 1) to 2^53 - 1)", -9007199254740991L, 9007199254740991L));

/** {@code Std.HashMap String ν} in the API encoding: an object of the values' codec, its keys sorted by code point. */
public static <V> Codec<Map<String, V>> apiObject(Codec<V> v) {
  return Codec.of(
      (m, out) -> {
        List<String> ks = new ArrayList<>(m.keySet());
        ks.sort(Codecs::compareCodePoints);
        out.append('{');
        for (int i = 0; i < ks.size(); i++) {
          if (i > 0) out.append(',');
          key(out, ks.get(i));
          v.encodeInto(m.get(ks.get(i)), out);
        }
        out.append('}');
      },
      (j, path) -> {
        if (j instanceof JsonValue.Num(String text)) {
          throw new DecodeError(path, "expected an object, got the number " + apiNumberText(text));
        }
        Map<String, JsonValue> o = decodeObject(j, path, "an object");
        List<String> ks = new ArrayList<>(o.keySet());
        ks.sort(Codecs::compareCodePoints);
        HashMap<String, V> m = new HashMap<>();
        for (String k : ks) {
          try {
            m.put(k, v.decodeValue(o.get(k), path));
          } catch (DecodeError e) {
            throw e.within(keyPath("", k));
          }
        }
        return PMap.of(m);
      });
}

/** {@code decodeField} in the API encoding: a missing member of a nullable type ({@code Option}, {@code Unit}) is null. */
public static <T> T apiDecodeField(Map<String, JsonValue> o, String path, String key, Codec<T> c) {
  if (!o.containsKey(key) && c.nullable()) return c.decodeValue(new JsonValue.Null(), path);
  return decodeField(o, path, key, c);
}

/** {@code describe} for the API decoders: a number is named as Lean writes it,
 * every other value as the canonical {@code describe} names it. Used only
 * through the API codecs below and {@code apiDecodeObject}/{@code apiDecodeEnum}/
 * {@code apiDecodeTag}; the canonical {@code describe} is unchanged. */
private static String apiDescribe(JsonValue j) {
  if (j instanceof JsonValue.Num(String text)) return "the number " + apiNumberText(text);
  return describe(j);
}

private static DecodeError apiExpected(String path, String what, JsonValue j) {
  return new DecodeError(path, "expected " + what + ", got " + apiDescribe(j));
}

/**
 * {@code c} with a number refused in Lean's words: wherever the canonical
 * codec's error would name the number as JS writes it, the API codec names
 * it as Lean writes it. {@code what} is what the API decoder expects there.
 * Every non-number goes to {@code c} unchanged.
 */
private static <T> Codec<T> apiWrap(Codec<T> c, String what) {
  return new Codec<T>() {
    @Override public void encodeInto(T v, StringBuilder out) { c.encodeInto(v, out); }
    @Override public T decodeValue(JsonValue j, String path) {
      if (j instanceof JsonValue.Num) throw apiExpected(path, what, j);
      return c.decodeValue(j, path);
    }
    @Override public boolean nullable() { return c.nullable(); }
  };
}

/** {@code Nat} in the API encoding: a string of digits. */
public static final Codec<BigInteger> API_NAT = apiWrap(NAT, "a Nat as a string of decimal digits");

/** {@code Int} in the API encoding: a string of digits. */
public static final Codec<BigInteger> API_INT = apiWrap(INT, "an Int as a string of decimal digits");

/** A {@code UInt} width the API number codecs do not cover, in the API encoding. */
public static Codec<Long> apiUintString(int bits) {
  return apiWrap(uint(bits), "a UInt" + bits + " as a string of decimal digits");
}

/** An {@code Int} width in the API encoding. */
public static Codec<Long> apiSint(int bits) {
  return apiWrap(sint(bits), "an Int" + bits + " as a string of decimal digits");
}

/** {@code Bool} in the API encoding. */
public static final Codec<Boolean> API_BOOL = apiWrap(BOOL, "a boolean");

/** {@code String} in the API encoding. */
public static final Codec<String> API_STRING = apiWrap(STRING, "a string");

/** {@code Unit} in the API encoding: {@code null}, a number named as Lean writes it. */
public static final Codec<Unit> API_UNIT = apiWrap(UNIT, "null");

/** {@code Char} in the API encoding. */
public static final Codec<Integer> API_CHAR = apiWrap(CHAR, "a string of one character");

/** {@code Float} in the API encoding. */
public static final Codec<Double> API_FLOAT =
    apiWrap(FLOAT, "a Float (its IEEE-754 bits as \"0x\" and 16 hex digits)");

/** {@code Fin} in the API encoding. */
public static Codec<BigInteger> apiFin(String bound) {
  return apiWrap(fin(bound), "a Nat as a string of decimal digits");
}

/** {@code List α} / {@code Array α} in the API encoding, over {@code a}'s API codec. */
public static <A> Codec<List<A>> apiList(Codec<A> a) {
  return apiWrap(list(a), "an array");
}

/** {@code Vector α n} in the API encoding, over {@code a}'s API codec. */
public static <A> Codec<List<A>> apiVector(Codec<A> a, long n) {
  return apiWrap(vector(a, n), "an array");
}

/**
 * {@code Option α} in the API encoding, over {@code a}'s API codec: a number
 * for a non-nullable {@code a} goes to {@code a} (named as {@code a} names
 * it, Lean's option decoder's too); for a nullable {@code a} it is refused
 * as Lean's does.
 */
public static <A> Codec<Optional<A>> apiOption(Codec<A> a) {
  if (a.nullable()) return apiWrap(option(a), "an object {\"some\": ...}");
  return option(a);
}

/** {@code Except ε α} in the API encoding, over the API codecs. */
public static <E, A> Codec<Result<E, A>> apiExcept(Codec<E> e, Codec<A> a) {
  return apiWrap(except(e, a), "an object {\"ok\": ...} or {\"error\": ...}");
}

/** {@code α × β} in the API encoding, over the API codecs. */
public static <A, B> Codec<Pair<A, B>> apiProd(Codec<A> a, Codec<B> b) {
  return apiWrap(prod(a, b), "an array of 2 elements");
}

/** {@code Std.HashMap} over non-string keys in the API encoding. */
public static <K, V> Codec<Map<K, V>> apiMap(Codec<K> k, Codec<V> v) {
  return apiWrap(map(k, v), "an array");
}

/** {@code Std.HashSet} in the API encoding. */
public static <K> Codec<Map<K, Unit>> apiSet(Codec<K> k) {
  return apiWrap(set(k), "an array");
}

/** {@code Std.TreeMap} in the API encoding. */
public static <K, V> Codec<TreeMap<K, V>> apiTreeMap(String kind, Codec<K> k, Codec<V> v) {
  return apiWrap(treeMap(kind, k, v), "an array");
}

/** {@code Std.TreeSet} in the API encoding. */
public static <K> Codec<TreeMap<K, Unit>> apiTreeSet(String kind, Codec<K> k) {
  return apiWrap(treeSet(kind, k), "an array");
}

/** {@code decodeObject} in the API encoding: a number is refused in Lean's words. */
public static Map<String, JsonValue> apiDecodeObject(JsonValue j, String path, String what) {
  if (j instanceof JsonValue.Num) throw apiExpected(path, what, j);
  return decodeObject(j, path, what);
}

/** {@code decodeEnum} in the API encoding: a number is refused in Lean's words. */
public static int apiDecodeEnum(JsonValue j, String path, String type, String... tags) {
  if (j instanceof JsonValue.Num) throw apiExpected(path, constructors(type, tags), j);
  return decodeEnum(j, path, type, tags);
}

/** {@code decodeTag} in the API encoding: a number tag is refused in Lean's words. */
public static int apiDecodeTag(Map<String, JsonValue> o, String path, String type, String... tags) {
  JsonValue t = o.get("tag");
  if (t instanceof JsonValue.Num) throw apiExpected(path, constructors(type, tags), t).within(".tag");
  return decodeTag(o, path, type, tags);
}

/**
 * {@code text} decoded with the API codec {@code c}, by the API parser (a repeated key keeps its
 * last value). Its errors are the canonical ones.
 *
 * @throws DecodeError naming the JSON path of the first malformed value
 */
public static <T> T apiDecode(Codec<T> c, String text) {
  JsonValue.Parsed p = new ApiParser(apiUtf8(text)).document();
  // the codecs recurse once per level: a deep document decodes on a large stack
  if (p.depth() <= Rt.INLINE_LEVELS) return c.decodeValue(p.value(), "$");
  return Rt.onBigStack(() -> c.decodeValue(p.value(), "$"), () -> new DecodeError("$",
      "nested too deeply to decode on this JVM's stack (" + p.depth() + " arrays and objects)"));
}

/** An API integer: a JSON number whose exact value is an integer in [lo, hi]; any other number is "got a number". */
private static long apiInt(JsonValue j, String path, String what, long lo, long hi) {
  if (j instanceof JsonValue.Num(String text)) {
    BigInteger n = apiWhole(text);
    if (n != null && n.compareTo(BigInteger.valueOf(lo)) >= 0 && n.compareTo(BigInteger.valueOf(hi)) <= 0) {
      return n.longValue();
    }
    throw new DecodeError(path, "expected " + what + ", got a number");
  }
  throw expected(path, what, j);
}

/**
 * The integer of a JSON number's text, decided on the text: {@code 4}, {@code 4.0}, {@code 4e0},
 * {@code 40e-1} and {@code -0} are integers; {@code 4.5} and {@code 1e-400} are not (null), and
 * nor is a whole number of more than 20 digits, which no API integer holds.
 */
private static BigInteger apiWhole(String text) {
  // decided on the text, the exponent saturated: BigDecimal rejects an
  // exponent beyond int's range (0e-3000000000 is 0, as Lean reads it)
  boolean neg = text.startsWith("-");
  String t = neg ? text.substring(1) : text;
  String mant = t;
  String expText = "0";
  int ei = -1;
  for (int i = 0; i < t.length(); i++) {
    if (t.charAt(i) == 'e' || t.charAt(i) == 'E') { ei = i; break; }
  }
  if (ei >= 0) { mant = t.substring(0, ei); expText = t.substring(ei + 1); }
  int dot = mant.indexOf('.');
  String ip = dot >= 0 ? mant.substring(0, dot) : mant;
  String frac = dot >= 0 ? mant.substring(dot + 1) : "";
  String digits = (ip + frac).replaceFirst("^0+", "");
  if (digits.isEmpty()) return BigInteger.ZERO;
  String sig = digits.replaceFirst("0+$", "");
  long e = saturatedExp(expText) - frac.length() + (digits.length() - sig.length());
  if (e < 0 || sig.length() + e > 20) return null;
  BigInteger n = new BigInteger(sig).multiply(BigInteger.TEN.pow((int) e));
  return neg ? n.negate() : n;
}

/** The exponent of a JSON number's text, saturated at +-1_000_000 (past
that every API range decision is settled). */
private static long saturatedExp(String expText) {
  boolean neg = expText.startsWith("-");
  String digits = expText.replaceFirst("^[+-]?0*", "");
  long v = 0;
  for (int i = 0; i < digits.length(); i++) {
    v = v * 10 + (digits.charAt(i) - '0');
    if (v > 1_000_000) return neg ? -1_000_001L : 1_000_001L;
  }
  return neg ? -v : v;
}

/**
 * A JSON number's literal as Lean writes it: {@code Lean.JsonNumber} printing
 * of the mantissa M and exponent e (the value is M / 10^e): with d the
 * mantissa's digits, exp = 9 + d - e (clamped at 0 from below); the digits
 * split e places from the right (or d + 9 when exp is negative), and a
 * negative exp is written e&lt;exp&gt; after a trailing-zero-stripped fraction.
 * So {@code 1e-400} is {@code 0.0000000001e-390}.
 */
private static String apiNumberText(String text) {
  boolean neg = text.startsWith("-");
  String t = neg ? text.substring(1) : text;
  String mant = t;
  String expText = "0";
  int ei = -1;
  for (int i = 0; i < t.length(); i++) {
    if (t.charAt(i) == 'e' || t.charAt(i) == 'E') { ei = i; break; }
  }
  if (ei >= 0) { mant = t.substring(0, ei); expText = t.substring(ei + 1); }
  int dot = mant.indexOf('.');
  String ip = dot >= 0 ? mant.substring(0, dot) : mant;
  String frac = dot >= 0 ? mant.substring(dot + 1) : "";
  String digits = (ip + frac).replaceFirst("^0+", "");
  boolean zero = digits.isEmpty();
  if (zero) digits = "0";
  String sign = neg && !zero ? "-" : "";
  String expDigits = expText.replaceFirst("^\\+", "");
  boolean expNeg = expDigits.startsWith("-");
  String expMag = (expNeg ? expDigits.substring(1) : expDigits).replaceFirst("^0+", "");
  if (expMag.length() > 18) {
    // an exponent of more than 18 digits, on the text: BigInteger's parse and
    // print of a million digits are quadratic (11 s). A positive one leaves
    // more zeros than any string holds (the literal, as below); a negative one
    // makes exp = 9 + d - e negative: the digits after "0.", then e<exp>.
    if (!expNeg) return text;
    String right = ("0".repeat(9) + digits).replaceFirst("0+$", "");
    return sign + "0." + right + "e-" + decimalPlus(expMag, frac.length() - 9L - digits.length());
  }
  BigInteger e = BigInteger.valueOf(frac.length()).subtract(new BigInteger(expDigits));
  if (e.signum() < 0) {
    int zeros;
    try { zeros = e.negate().intValueExact(); } catch (ArithmeticException ex) { return text; }
    return sign + digits + "0".repeat(zeros);
  }
  if (e.signum() == 0) return sign + digits;
  BigInteger d = BigInteger.valueOf(digits.length());
  BigInteger expRaw = BigInteger.valueOf(9).add(d).subtract(e);
  int p = (expRaw.signum() < 0 ? d.add(BigInteger.valueOf(9)) : e).intValue();
  String left;
  String rem;
  if (p >= digits.length()) { left = "0"; rem = digits; } else { left = digits.substring(0, digits.length() - p); rem = digits.substring(digits.length() - p); }
  if (expRaw.signum() >= 0 && rem.replace("0", "").isEmpty()) return sign + left;
  String right = ("0".repeat(p - rem.length()) + rem).replaceFirst("0+$", "");
  return sign + left + "." + right + (expRaw.signum() < 0 ? "e" + expRaw : "");
}

/** {@code mag + delta}, in decimal: {@code mag} has more than 18 digits and no
leading zero, and |delta| is below 10^18, so only the low 18 digits change,
with at most one carry or borrow into the rest. Linear in the length. */
private static String decimalPlus(String mag, long delta) {
  final long base = 1_000_000_000_000_000_000L;
  int cut = mag.length() - 18;
  char[] high = mag.substring(0, cut).toCharArray();
  long low = Long.parseLong(mag.substring(cut)) + delta;
  int step = low >= base ? 1 : low < 0 ? -1 : 0;
  low -= step * base;
  for (int i = high.length - 1; step != 0 && i >= 0; i--) {
    int v = high[i] - '0' + step;
    step = v > 9 ? 1 : v < 0 ? -1 : 0;
    high[i] = (char) ('0' + (v + 10) % 10);
  }
  String h = (step == 1 ? "1" : "") + new String(high).replaceFirst("^0+", "");
  String l = Long.toString(low);
  return h.isEmpty() ? l : h + "0".repeat(18 - l.length()) + l;
}

  /**
   * {@code text} in UTF-8, except that a lone surrogate (which UTF-8 cannot hold, and {@code
   * getBytes} would replace by {@code ?}) is written as the 3 bytes of its code unit
   * (generalized UTF-8), for string() to read back: the string decoder then rejects
   * it, as it does an escaped one.
   */
  private static byte[] apiUtf8(String text) {
    int n = text.length();
    int k = 0;
    while (k < n && !Character.isSurrogate(text.charAt(k))) k++;
    if (k == n) return text.getBytes(java.nio.charset.StandardCharsets.UTF_8);
    java.io.ByteArrayOutputStream out = new java.io.ByteArrayOutputStream(n + 16);
    byte[] head = text.substring(0, k).getBytes(java.nio.charset.StandardCharsets.UTF_8);
    out.write(head, 0, head.length);
    for (int i = k; i < n; i++) {
      char c = text.charAt(i);
      if (c < 0x80) {
        out.write(c);
      } else if (c < 0x800) {
        out.write(0xc0 | (c >> 6));
        out.write(0x80 | (c & 0x3f));
      } else if (Character.isHighSurrogate(c) && i + 1 < n && Character.isLowSurrogate(text.charAt(i + 1))) {
        int cp = Character.toCodePoint(c, text.charAt(++i));
        out.write(0xf0 | (cp >> 18));
        out.write(0x80 | ((cp >> 12) & 0x3f));
        out.write(0x80 | ((cp >> 6) & 0x3f));
        out.write(0x80 | (cp & 0x3f));
      } else {
        out.write(0xe0 | (c >> 12));
        out.write(0x80 | ((c >> 6) & 0x3f));
        out.write(0x80 | (c & 0x3f));
      }
    }
    return out.toByteArray();
  }

  /** The parser of {@link #apiDecode}: the canonical parser ({@link JsonValue}), except that a repeated key keeps its last value. */
  private static final class ApiParser {
    /** The whole document, as {@code JsonValue.parseDepth} reads it. */
    JsonValue.Parsed document() {
      ws();
      JsonValue v = value();
      ws();
      if (i != s.length) throw fail("trailing input");
      return new JsonValue.Parsed(v, maxDepth);
    }

    private final byte[] s;
    private int i;
    private int depth;
    private int maxDepth;

    ApiParser(byte[] s) {
      this.s = s;
    }

    private DecodeError fail(String what) {
      return new DecodeError("$", "not JSON: " + what + " at byte " + i);
    }

    private void enter() {
      if (++depth > JsonValue.MAX_DEPTH) {
        throw new DecodeError("$", "nested too deeply (more than " + JsonValue.MAX_DEPTH + " arrays and objects)");
      }
      if (depth > maxDepth) maxDepth = depth;
    }

    private int peek() {
      return i < s.length ? s[i] & 0xff : -1;
    }

    private void ws() {
      while (peek() == ' ' || peek() == '\t' || peek() == '\n' || peek() == '\r') i++;
    }

    private JsonValue lit(String word, JsonValue v) {
      byte[] w = word.getBytes(java.nio.charset.StandardCharsets.US_ASCII);
      if (i + w.length > s.length) throw fail("unexpected character");
      for (int k = 0; k < w.length; k++) if (s[i + k] != w[k]) throw fail("unexpected character");
      i += w.length;
      return v;
    }

    /** An array or object being parsed: its elements, or its members and the pending key. */
    private static final class Open {
      final List<JsonValue> xs;
      final Map<String, JsonValue> kvs;
      String key;

      Open(boolean array) {
        xs = array ? new ArrayList<>() : null;
        kvs = array ? null : new java.util.LinkedHashMap<>();
      }

      JsonValue close() {
        return xs != null ? new JsonValue.Arr(java.util.Collections.unmodifiableList(xs)) : new JsonValue.Obj(java.util.Collections.unmodifiableMap(kvs));
      }
    }

    /** A scalar, or null when {@code c} opens an array or object. */
    private JsonValue scalar(int c) {
      if (c == -1) throw fail("unexpected end");
      if (c == 'n') return lit("null", new JsonValue.Null());
      if (c == 't') return lit("true", new JsonValue.Bool(true));
      if (c == 'f') return lit("false", new JsonValue.Bool(false));
      if (c == '"') return new JsonValue.Str(string());
      if (c == '[' || c == '{') return null;
      return number();
    }

    /** The key of an object member and its colon. */
    private String key() {
      ws();
      if (peek() != '"') throw fail("expected a key");
      String k = string();
      ws();
      if (peek() != ':') throw fail("expected :");
      i++;
      ws();
      return k;
    }

    /** A value, with an explicit stack of the open arrays and objects (no recursion). */
    private JsonValue value() {
      ArrayList<Open> stack = new ArrayList<>();
      while (true) {
        // a value starts here
        int c = peek();
        JsonValue v = scalar(c);
        if (v == null) {
          enter();
          i++;
          Open o = new Open(c == '[');
          ws();
          int end = c == '[' ? ']' : '}';
          if (peek() == end) {
            i++;
            depth--;
            v = o.close();
          } else {
            if (o.kvs != null) o.key = key();
            else ws();
            stack.add(o);
            continue;
          }
        }
        // v is complete: add it to the innermost open container, closing those that end
        while (true) {
          if (stack.isEmpty()) return v;
          Open o = stack.getLast();
          if (o.xs != null) o.xs.add(v);
          else o.kvs.put(o.key, v);
          ws();
          int end = o.xs != null ? ']' : '}';
          if (peek() == ',') {
            i++;
            if (o.kvs != null) o.key = key();
            else ws();
            break;
          } else if (peek() == end) {
            i++;
            depth--;
            stack.removeLast();
            v = o.close();
          } else {
            throw fail(o.xs != null ? "expected , or ]" : "expected , or }");
          }
        }
      }
    }

    private int digits() {
      int start = i;
      while (peek() >= '0' && peek() <= '9') i++;
      return i - start;
    }

    private JsonValue number() {
      int start = i;
      if (peek() == '-') i++;
      if (peek() == '0') {
        i++;
      } else if (peek() >= '1' && peek() <= '9') {
        digits();
      } else {
        throw fail("unexpected character");
      }
      if (peek() == '.') {
        i++;
        if (digits() == 0) throw fail("expected a digit");
      }
      if (peek() == 'e' || peek() == 'E') {
        i++;
        boolean neg = false;
        if (peek() == '+' || peek() == '-') {
          neg = peek() == '-';
          i++;
        }
        int expStart = i;
        if (digits() == 0) throw fail("expected a digit");
        if (!neg) {
          int k = expStart;
          while (k < i && s[k] == '0') k++;
          boolean tooLarge = i - k > 6;
          if (i - k == 6) {
            String limit = "100000";
            for (int j = 0; !tooLarge && j < 6; j++) {
              tooLarge = s[k + j] > (byte) limit.charAt(j);
              if (s[k + j] < (byte) limit.charAt(j)) break;
            }
          }
          if (tooLarge) {
            throw new DecodeError("$", "not JSON: offset " + charOffset() + ": exponent too large");
          }
        }
      }
      return new JsonValue.Num(new String(s, start, i - start, java.nio.charset.StandardCharsets.US_ASCII));
    }

    /** The character offset Lean reports: code points in s[0..i), each UTF-8
     * (or generalized UTF-8) sequence counting once. */
    private int charOffset() {
      int n = 0;
      for (int k = 0; k < i; ) {
        int b = s[k] & 0xff;
        k += b < 0x80 ? 1 : b < 0xe0 ? 2 : b < 0xf0 ? 3 : 4;
        n++;
      }
      return n;
    }

    private static int hex(int c) {
      if (c >= '0' && c <= '9') return c - '0';
      if (c >= 'a' && c <= 'f') return c - 'a' + 10;
      if (c >= 'A' && c <= 'F') return c - 'A' + 10;
      return -1;
    }

    private char hex4() {
      int u = 0;
      for (int k = 0; k < 4; k++) {
        int d = i + k < s.length ? hex(s[i + k] & 0xff) : -1;
        if (d < 0) throw fail("bad \\u escape");
        u = u * 16 + d;
      }
      i += 4;
      return (char) u;
    }

    /** Bytes {@code from} to {@code to}, written by {@code apiUtf8}, as UTF-16. */
    private void generalized(StringBuilder out, int from, int to) {
      for (int k = from; k < to; ) {
        int b = s[k] & 0xff;
        if (b < 0x80) {
          out.append((char) b);
          k++;
        } else if (b < 0xe0) {
          out.append((char) (((b & 0x1f) << 6) | (s[k + 1] & 0x3f)));
          k += 2;
        } else if (b < 0xf0) {
          out.append((char) (((b & 0x0f) << 12) | ((s[k + 1] & 0x3f) << 6) | (s[k + 2] & 0x3f)));
          k += 3;
        } else {
          int cp = ((b & 0x07) << 18) | ((s[k + 1] & 0x3f) << 12) | ((s[k + 2] & 0x3f) << 6) | (s[k + 3] & 0x3f);
          out.appendCodePoint(cp);
          k += 4;
        }
      }
    }

    /** `s` with each lone surrogate as U+FFFD, as Lean's parser reads it; a
     * valid pair (an astral character) is kept. */
    private static String cleanSurrogates(String s) {
      StringBuilder out = null;
      for (int k = 0; k < s.length(); k++) {
        char c = s.charAt(k);
        if (Character.isHighSurrogate(c) && k + 1 < s.length() && Character.isLowSurrogate(s.charAt(k + 1))) {
          if (out != null) out.append(c).append(s.charAt(k + 1));
          k++;
        } else if (Character.isSurrogate(c)) {
          if (out == null) {
            out = new StringBuilder(s.length());
            out.append(s, 0, k);
          }
          out.append('�');
        } else if (out != null) {
          out.append(c);
        }
      }
      return out == null ? s : out.toString();
    }

    private String string() {
      i++;
      StringBuilder out = new StringBuilder();
      while (true) {
        int c = peek();
        if (c == -1) throw fail("unterminated string");
        if (c == '"') {
          i++;
          return cleanSurrogates(out.toString());
        }
        if (c == '\\') {
          i++;
          char e;
          switch (peek()) {
            case '"' -> e = '"';
            case '\\' -> e = '\\';
            case '/' -> e = '/';
            case 'b' -> e = '\b';
            case 'f' -> e = '\f';
            case 'n' -> e = '\n';
            case 'r' -> e = '\r';
            case 't' -> e = '\t';
            case 'u' -> {
              i++;
              out.append(hex4());
              continue;
            }
            default -> throw fail("bad escape");
          }
          i++;
          out.append(e);
        } else if (c < 0x20) {
          throw fail("control character in a string");
        } else {
          // a run of plain UTF-8 bytes
          int start = i;
          boolean surrogate = false;
          while (peek() >= 0x20 && peek() != '"' && peek() != '\\') {
            // 0xED 0xA0-0xBF: a lone surrogate written by utf8
            if (s[i] == (byte) 0xed && i + 1 < s.length && (s[i + 1] & 0xff) >= 0xa0) surrogate = true;
            i++;
          }
          if (surrogate) {
            generalized(out, start, i);
          } else {
            out.append(new String(s, start, i - start, java.nio.charset.StandardCharsets.UTF_8));
          }
        }
      }
    }
  }

}
