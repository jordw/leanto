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

  /** {@code v} as JSON text. */
  default String encode(T v) {
    StringBuilder out = new StringBuilder();
    encodeInto(v, out);
    return out.toString();
  }

  /**
   * A value from JSON text.
   *
   * @throws DecodeError naming the JSON path of the first malformed value
   */
  default T decode(String text) {
    return decodeValue(JsonValue.parse(text), "$");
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
