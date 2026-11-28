// leanto runtime for Java. Copied next to generated code by `leanto gen`.
package leanto.rt;

/** Lean's `Except ε α`: {@code Ok} (`.ok a`) or {@code Err} (`.error e`). */
public sealed interface Result<E, A> {
  /** `Except.ok value`. */
  record Ok<E, A>(A value) implements Result<E, A> {}

  /** `Except.error error`. */
  record Err<E, A>(E error) implements Result<E, A> {}
}
