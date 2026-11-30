// leanto runtime for Java. Copied next to generated code by `leanto gen`.
package leanto.rt;

/**
 * Malformed JSON given to a decoder (docs/design.md §3.5): the JSON path of the first malformed
 * value ({@code $.items[2].qty}) and what was wrong with it. The message is {@code path: detail}.
 */
public final class DecodeError extends RuntimeException {
  private static final long serialVersionUID = 1L;

  private final String path;
  private final String detail;

  public DecodeError(String path, String detail) {
    super(path + ": " + detail);
    this.path = path;
    this.detail = detail;
  }

  /** The JSON path of the malformed value ({@code $} for the whole document). */
  public String path() {
    return path;
  }

  /** What was wrong with it. */
  public String detail() {
    return detail;
  }
}
