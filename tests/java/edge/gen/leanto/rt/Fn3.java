// leanto runtime for Java. Copied next to generated code by `leanto gen`.
package leanto.rt;

/** A function of 3 arguments (`java.util.function` stops at two). */
@FunctionalInterface
public interface Fn3<A1, A2, A3, R> {
  R apply(A1 a1, A2 a2, A3 a3);
}
