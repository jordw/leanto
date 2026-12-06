// leanto runtime for Java. Copied next to generated code by `leanto gen`.
package leanto.rt;

import java.util.function.BiConsumer;
import java.util.function.BiFunction;

/**
 * Encodes values of {@code T} as JSON text and decodes them back, validating (docs/design.md
 * §3.5). The text is Lean's {@code Leanto.encodeJson}'s, character for character. Every generated
 * type has one ({@code LineItem.CODEC}, or {@code Pair.codec(Codecs.NAT)} for a generic type);
 * the builtin types' are in {@link Codecs}.
 */
public interface Codec<T> {
  /** {@code v} as JSON, appended to {@code out}. */
  void encodeInto(T v, StringBuilder out);

  /** A value from parsed JSON at {@code path} ({@code $} for a whole document). */
  T decodeValue(JsonValue j, String path);

  /**
   * Whether the encoding can be {@code null} ({@code Unit}, {@code Option}): an {@code Option} of
   * such a type writes {@code some v} as {@code {"some": v}}.
   */
  default boolean nullable() {
    return false;
  }

  /**
   * {@code v} as JSON text. A value of a recursive type nested deeper than the calling thread's
   * stack would allow is encoded on a thread with a large stack (as {@link #decode} decodes it);
   * one whose JSON would nest deeper than {@link JsonValue#MAX_DEPTH} levels, which no decoder
   * would accept, is refused with an {@code IllegalArgumentException}.
   */
  default String encode(T v) {
    int[] st = Rt.encoding();
    if (st[1] != 0) {
      // inside an encode already (a codec calling encode)
      StringBuilder out = new StringBuilder();
      encodeInto(v, out);
      return out.toString();
    }
    st[1] = 1;
    try {
      StringBuilder out = new StringBuilder();
      encodeInto(v, out);
      return out.toString();
    } catch (Rt.TooDeep e) {
      // past Rt.INLINE_LEVELS levels of a recursive type: again, on a large stack
      String text = Rt.onBigStack(() -> {
        int[] big = Rt.encoding();
        big[1] = 2;
        StringBuilder out = new StringBuilder();
        encodeInto(v, out);
        return out.toString();
      }, () -> new IllegalArgumentException(
          "the value is nested too deeply to encode on this JVM's stack"));
      if (JsonValue.nesting(text) > JsonValue.MAX_DEPTH) {
        throw new IllegalArgumentException("the value's JSON would nest more than " + JsonValue.MAX_DEPTH
            + " arrays and objects, which the decoders refuse");
      }
      return text;
    } finally {
      st[0] = 0;
      st[1] = 0;
    }
  }

  /**
   * A value from JSON text.
   *
   * @throws DecodeError naming the JSON path of the first malformed value
   */
  default T decode(String text) {
    JsonValue.Parsed p = JsonValue.parseDepth(text);
    // the codecs recurse once per level: a deep document decodes on a large stack
    if (p.depth() <= Rt.INLINE_LEVELS) return decodeValue(p.value(), "$");
    return Rt.onBigStack(() -> decodeValue(p.value(), "$"), () -> new DecodeError("$",
        "nested too deeply to decode on this JVM's stack (" + p.depth() + " arrays and objects)"));
  }

  /**
   * The codec of a recursive type: {@link #of}, counting the levels it encodes so that {@link
   * #encode} can move a deep value to a large stack.
   */
  static <T> Codec<T> ofRecursive(BiConsumer<T, StringBuilder> enc, BiFunction<JsonValue, String, T> dec) {
    return new Codec<T>() {
      @Override
      public void encodeInto(T v, StringBuilder out) {
        int[] st = Rt.encoding();
        if (st[1] == 1 && ++st[0] > Rt.INLINE_LEVELS) throw Rt.TooDeep.INSTANCE;
        try {
          enc.accept(v, out);
        } finally {
          if (st[1] == 1) st[0]--;
        }
      }

      @Override
      public T decodeValue(JsonValue j, String path) {
        return dec.apply(j, path);
      }
    };
  }

  /** The codec of an encoder and a decoder. */
  static <T> Codec<T> of(BiConsumer<T, StringBuilder> enc, BiFunction<JsonValue, String, T> dec) {
    return new Codec<T>() {
      @Override
      public void encodeInto(T v, StringBuilder out) {
        enc.accept(v, out);
      }

      @Override
      public T decodeValue(JsonValue j, String path) {
        return dec.apply(j, path);
      }
    };
  }
}
