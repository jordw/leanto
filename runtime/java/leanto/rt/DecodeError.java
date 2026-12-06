// leanto runtime for Java. Copied next to generated code by `leanto gen`.
package leanto.rt;

import java.util.ArrayList;

/**
 * Malformed JSON given to a decoder (docs/design.md §3.5): the JSON path of the first malformed
 * value ({@code $.items[2].qty}) and what was wrong with it. The message is {@code path: detail}.
 */
public final class DecodeError extends RuntimeException {
  private static final long serialVersionUID = 1L;

  private final String path;
  private final String detail;
  // the steps from `path` down to the malformed value, innermost first: the
  // decoders add them as the error leaves each array and object, so that
  // decoding builds no path at all until a value is malformed (a path per
  // level would make a deep document's decoding quadratic)
  private ArrayList<String> steps;

  public DecodeError(String path, String detail) {
    this.path = path;
    this.detail = detail;
  }

  /** This error, inside step {@code step} ({@code .key}, {@code [2]}) of where it was thrown. */
  DecodeError within(String step) {
    if (steps == null) steps = new ArrayList<>();
    steps.add(step);
    return this;
  }

  /** The JSON path of the malformed value ({@code $} for the whole document). */
  public String path() {
    if (steps == null) return path;
    StringBuilder s = new StringBuilder(path);
    for (int i = steps.size() - 1; i >= 0; i--) s.append(steps.get(i));
    return s.toString();
  }

  /** What was wrong with it. */
  public String detail() {
    return detail;
  }

  @Override
  public String getMessage() {
    return path() + ": " + detail;
  }
}
