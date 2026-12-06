// leanto runtime for Java. Copied next to generated code by `leanto gen`.
package leanto.rt;

import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

/**
 * Parsed JSON, as the codecs (docs/design.md §3.5) read it. Strings keep their UTF-16 units, so
 * that a lone surrogate can be reported as such rather than lost.
 */
public sealed interface JsonValue {
  /** {@code null}. */
  record Null() implements JsonValue {}

  /** {@code true} or {@code false}. */
  record Bool(boolean value) implements JsonValue {}

  /** A number, as written. */
  record Num(String text) implements JsonValue {}

  /** A string. */
  record Str(String value) implements JsonValue {}

  /** An array. */
  record Arr(List<JsonValue> items) implements JsonValue {}

  /** An object: members in order; a repeated key's last value wins, as in {@code JSON.parse}. */
  record Obj(Map<String, JsonValue> members) implements JsonValue {}

  /**
   * The deepest nesting of arrays and objects {@link #parse} accepts (a {@link DecodeError}
   * past it), as Go's decoders: parsing is a loop, and a document nested deeper than a thread's
   * stack allows decodes on a thread of its own with a large stack ({@link Codec#decode}), so a
   * deep document is rejected, never a {@code StackOverflowError} (docs/limitations.md). The
   * system property {@code leanto.maxJsonDepth} changes it (a 1,000,000-deep document takes about
   * 3 s and a few hundred MB of stack to decode).
   */
  int MAX_DEPTH = Integer.getInteger("leanto.maxJsonDepth", 100_000);

  /** Parse JSON text; a {@link DecodeError} at {@code $} names the byte where it is not JSON. */
  static JsonValue parse(String text) {
    return parseDepth(text).value();
  }

  /** A parsed document and how deeply its arrays and objects nest. */
  record Parsed(JsonValue value, int depth) {}

  /** {@link #parse}, and the document's nesting. */
  static Parsed parseDepth(String text) {
    Parser p = new Parser(utf8(text));
    p.ws();
    JsonValue v = p.value();
    p.ws();
    if (p.i != p.s.length) throw p.fail("trailing input");
    return new Parsed(v, p.maxDepth);
  }

  /** How deeply the arrays and objects of JSON text {@code s} (well formed) nest. */
  static int nesting(CharSequence s) {
    int d = 0;
    int max = 0;
    boolean str = false;
    for (int k = 0; k < s.length(); k++) {
      char c = s.charAt(k);
      if (str) {
        if (c == '\\') k++;
        else if (c == '"') str = false;
      } else if (c == '"') {
        str = true;
      } else if (c == '[' || c == '{') {
        max = Math.max(max, ++d);
      } else if (c == ']' || c == '}') {
        d--;
      }
    }
    return max;
  }

  /**
   * {@code text} in UTF-8, except that a lone surrogate (which UTF-8 cannot hold, and {@code
   * getBytes} would replace by {@code ?}) is written as the 3 bytes of its code unit
   * (generalized UTF-8), for {@link Parser#string} to read back: the string decoder then rejects
   * it, as it does an escaped one.
   */
  private static byte[] utf8(String text) {
    int n = text.length();
    int k = 0;
    while (k < n && !Character.isSurrogate(text.charAt(k))) k++;
    if (k == n) return text.getBytes(StandardCharsets.UTF_8);
    java.io.ByteArrayOutputStream out = new java.io.ByteArrayOutputStream(n + 16);
    byte[] head = text.substring(0, k).getBytes(StandardCharsets.UTF_8);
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

  /** The parser of {@link #parse}. */
  final class Parser {
    private final byte[] s;
    private int i;
    private int depth;
    private int maxDepth;

    private Parser(byte[] s) {
      this.s = s;
    }

    private DecodeError fail(String what) {
      return new DecodeError("$", "not JSON: " + what + " at byte " + i);
    }

    private void enter() {
      if (++depth > MAX_DEPTH) {
        throw new DecodeError("$", "nested too deeply (more than " + MAX_DEPTH + " arrays and objects)");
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
      byte[] w = word.getBytes(StandardCharsets.US_ASCII);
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
        kvs = array ? null : new LinkedHashMap<>();
      }

      JsonValue close() {
        return xs != null ? new Arr(Collections.unmodifiableList(xs)) : new Obj(Collections.unmodifiableMap(kvs));
      }
    }

    /** A scalar, or null when {@code c} opens an array or object. */
    private JsonValue scalar(int c) {
      if (c == -1) throw fail("unexpected end");
      if (c == 'n') return lit("null", new Null());
      if (c == 't') return lit("true", new Bool(true));
      if (c == 'f') return lit("false", new Bool(false));
      if (c == '"') return new Str(string());
      if (c == '[' || c == '{') return null;
      return number();
    }

    /** The key of an object member and its colon. */
    private String key(Map<String, JsonValue> kvs) {
      ws();
      if (peek() != '"') throw fail("expected a key");
      String k = string();
      // Lean's parser rejects a repeated key (docs/design.md §3.5)
      if (kvs.containsKey(k)) {
        StringBuilder q = new StringBuilder();
        Codecs.str(q, k);
        throw new DecodeError("$", "duplicate key " + q + " in an object");
      }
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
            if (o.kvs != null) o.key = key(o.kvs);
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
            if (o.kvs != null) o.key = key(o.kvs);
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
        if (peek() == '+' || peek() == '-') i++;
        if (digits() == 0) throw fail("expected a digit");
      }
      return new Num(new String(s, start, i - start, StandardCharsets.US_ASCII));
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

    /** Bytes {@code from} to {@code to}, written by {@link JsonValue#utf8}, as UTF-16. */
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

    private String string() {
      i++;
      StringBuilder out = new StringBuilder();
      while (true) {
        int c = peek();
        if (c == -1) throw fail("unterminated string");
        if (c == '"') {
          i++;
          return out.toString();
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
            out.append(new String(s, start, i - start, StandardCharsets.UTF_8));
          }
        }
      }
    }
  }
}
