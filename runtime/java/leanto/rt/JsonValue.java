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
   * The deepest nesting of arrays and objects {@link #parse} accepts: the codecs recurse once per
   * level, so a deeper document is rejected (a {@link DecodeError}) before it can overflow the
   * stack. Every backend has the same limit (docs/limitations.md).
   */
  int MAX_DEPTH = 512;

  /** Parse JSON text; a {@link DecodeError} at {@code $} names the byte where it is not JSON. */
  static JsonValue parse(String text) {
    Parser p = new Parser(text.getBytes(StandardCharsets.UTF_8));
    p.ws();
    JsonValue v = p.value();
    p.ws();
    if (p.i != p.s.length) throw p.fail("trailing input");
    return v;
  }

  /** The parser of {@link #parse}. */
  final class Parser {
    private final byte[] s;
    private int i;
    private int depth;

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

    private JsonValue value() {
      int c = peek();
      if (c == -1) throw fail("unexpected end");
      if (c == 'n') return lit("null", new Null());
      if (c == 't') return lit("true", new Bool(true));
      if (c == 'f') return lit("false", new Bool(false));
      if (c == '"') return new Str(string());
      if (c == '[') {
        enter();
        i++;
        List<JsonValue> xs = new ArrayList<>();
        ws();
        if (peek() == ']') {
          i++;
          depth--;
          return new Arr(Collections.unmodifiableList(xs));
        }
        while (true) {
          ws();
          xs.add(value());
          ws();
          if (peek() == ',') {
            i++;
          } else if (peek() == ']') {
            i++;
            depth--;
            return new Arr(Collections.unmodifiableList(xs));
          } else {
            throw fail("expected , or ]");
          }
        }
      }
      if (c == '{') {
        enter();
        i++;
        Map<String, JsonValue> kvs = new LinkedHashMap<>();
        ws();
        if (peek() == '}') {
          i++;
          depth--;
          return new Obj(Collections.unmodifiableMap(kvs));
        }
        while (true) {
          ws();
          if (peek() != '"') throw fail("expected a key");
          String k = string();
          ws();
          if (peek() != ':') throw fail("expected :");
          i++;
          ws();
          kvs.put(k, value());
          ws();
          if (peek() == ',') {
            i++;
          } else if (peek() == '}') {
            i++;
            depth--;
            return new Obj(Collections.unmodifiableMap(kvs));
          } else {
            throw fail("expected , or }");
          }
        }
      }
      return number();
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
          while (peek() >= 0x20 && peek() != '"' && peek() != '\\') i++;
          out.append(new String(s, start, i - start, StandardCharsets.UTF_8));
        }
      }
    }
  }
}
