// leanto runtime for Java. Copied next to generated code by `leanto gen`.
//
// Only the operations whose Java behaviour differs from Lean's, or that the
// JDK has no one-call form for, live here (plan.md §3.4); everything else
// prints as a native operator or method. `Nat` and `Int` are `BigInteger`;
// `UInt8`..`UInt64` are `long` holding the unsigned value (for `UInt64`, its
// bit pattern). Lists are immutable `java.util.List`s.
package leanto.rt;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Optional;
import java.util.function.BiFunction;
import java.util.function.Function;

/** Helpers called by generated code. */
public final class Rt {
  private Rt() {}

  private static final BigInteger INT_MAX = BigInteger.valueOf(Integer.MAX_VALUE);

  // Nat and Int

  /** `Nat` subtraction truncates at zero: `3 - 5 = 0`. */
  public static BigInteger natSub(BigInteger a, BigInteger b) {
    return a.compareTo(b) > 0 ? a.subtract(b) : BigInteger.ZERO;
  }

  /** `Nat` division by zero is zero (`BigInteger.divide` throws). */
  public static BigInteger natDiv(BigInteger a, BigInteger b) {
    return b.signum() == 0 ? BigInteger.ZERO : a.divide(b);
  }

  /** `Nat` modulo zero is the dividend. */
  public static BigInteger natMod(BigInteger a, BigInteger b) {
    return b.signum() == 0 ? a : a.mod(b);
  }

  /**
   * `Int` division is Euclidean (`Int.ediv`): the remainder is never negative.
   * `BigInteger.divide` truncates toward zero instead. Division by zero is zero.
   */
  public static BigInteger intDiv(BigInteger a, BigInteger b) {
    if (b.signum() == 0) return BigInteger.ZERO;
    BigInteger[] qr = a.divideAndRemainder(b); // remainder has the sign of a
    if (qr[1].signum() >= 0) return qr[0];
    return b.signum() > 0 ? qr[0].subtract(BigInteger.ONE) : qr[0].add(BigInteger.ONE);
  }

  /** `Int` modulo (`Int.emod`): in `[0, |b|)`; modulo zero is the dividend. */
  public static BigInteger intMod(BigInteger a, BigInteger b) {
    return b.signum() == 0 ? a : a.mod(b.abs());
  }

  /** `n >>> k` on `Nat`: any shift amount (a huge one gives 0). */
  public static BigInteger shiftRight(BigInteger a, BigInteger k) {
    return k.compareTo(INT_MAX) > 0 ? BigInteger.ZERO : a.shiftRight(k.intValue());
  }

  /** `n <<< k` on `Nat`. */
  public static BigInteger shiftLeft(BigInteger a, BigInteger k) {
    return a.shiftLeft(k.intValueExact());
  }

  /** `String.length` counts Unicode code points, not UTF-16 units. */
  public static BigInteger stringLength(String s) {
    return BigInteger.valueOf(s.codePointCount(0, s.length()));
  }

  // UIntN (as long)

  /** `UInt8`..`UInt32` division: by zero is zero. */
  public static long uintDiv(long a, long b) {
    return b == 0 ? 0 : a / b;
  }

  /** `UInt8`..`UInt32` modulo: modulo zero is the dividend. */
  public static long uintMod(long a, long b) {
    return b == 0 ? a : a % b;
  }

  /** `UInt64` division (unsigned): by zero is zero. */
  public static long uint64Div(long a, long b) {
    return b == 0 ? 0 : Long.divideUnsigned(a, b);
  }

  /** `UInt64` modulo (unsigned): modulo zero is the dividend. */
  public static long uint64Mod(long a, long b) {
    return b == 0 ? a : Long.remainderUnsigned(a, b);
  }

  /** `UInt64.toNat`: the unsigned value of the bit pattern. */
  public static BigInteger uint64ToNat(long a) {
    BigInteger n = BigInteger.valueOf(a);
    return a >= 0 ? n : n.add(BigInteger.ONE.shiftLeft(64));
  }

  // Lists

  /** `List.foldl f init xs`. */
  public static <A, B> B foldl(BiFunction<B, A, B> f, B init, List<A> xs) {
    B acc = init;
    for (A x : xs) acc = f.apply(acc, x);
    return acc;
  }

  /** `x :: xs`. */
  public static <A> List<A> cons(A x, List<A> xs) {
    List<A> out = new ArrayList<>(xs.size() + 1);
    out.add(x);
    out.addAll(xs);
    return Collections.unmodifiableList(out);
  }

  /** `xs ++ ys`. */
  public static <A> List<A> append(List<A> xs, List<A> ys) {
    if (xs.isEmpty()) return ys;
    if (ys.isEmpty()) return xs;
    List<A> out = new ArrayList<>(xs.size() + ys.size());
    out.addAll(xs);
    out.addAll(ys);
    return Collections.unmodifiableList(out);
  }

  /** `Array.push xs x`. */
  public static <A> List<A> push(List<A> xs, A x) {
    List<A> out = new ArrayList<>(xs.size() + 1);
    out.addAll(xs);
    out.add(x);
    return Collections.unmodifiableList(out);
  }

  /** `List.filterMap f xs`. */
  public static <A, B> List<B> filterMap(Function<A, Optional<B>> f, List<A> xs) {
    List<B> out = new ArrayList<>();
    for (A x : xs) f.apply(x).ifPresent(out::add);
    return Collections.unmodifiableList(out);
  }

  /** `List.eraseIdx xs i`: out of range leaves the list unchanged. */
  public static <A> List<A> eraseIdx(List<A> xs, BigInteger i) {
    if (i.compareTo(BigInteger.valueOf(xs.size())) >= 0) return xs;
    List<A> out = new ArrayList<>(xs);
    out.remove(i.intValue());
    return Collections.unmodifiableList(out);
  }

  /** `List.range n` = `[0, …, n-1]`. */
  public static List<BigInteger> range(BigInteger n) {
    int k = n.intValueExact();
    List<BigInteger> out = new ArrayList<>(k);
    for (int i = 0; i < k; i++) out.add(BigInteger.valueOf(i));
    return Collections.unmodifiableList(out);
  }

  /** `List.replicate n a`. */
  public static <A> List<A> replicate(BigInteger n, A a) {
    return Collections.nCopies(n.intValueExact(), a);
  }

  /** `List.headD xs d`. */
  public static <A> A headD(List<A> xs, A d) {
    return xs.isEmpty() ? d : xs.getFirst();
  }

  /** `List.head? xs`. */
  public static <A> Optional<A> head(List<A> xs) {
    return xs.isEmpty() ? Optional.empty() : Optional.of(xs.getFirst());
  }

  /** `List.getLast? xs`. */
  public static <A> Optional<A> last(List<A> xs) {
    return xs.isEmpty() ? Optional.empty() : Optional.of(xs.getLast());
  }

  /**
   * `xs[i]!`: out of range, Lean panics (a message, then continues) and returns
   * `default`; here it returns {@code dflt}.
   */
  public static <A> A getBang(List<A> xs, BigInteger i, A dflt) {
    return i.compareTo(BigInteger.valueOf(xs.size())) < 0 ? xs.get(i.intValue()) : dflt;
  }

  /** `Array.set! xs i v`: out of range leaves the array unchanged. */
  public static <A> List<A> set(List<A> xs, BigInteger i, A v) {
    if (i.compareTo(BigInteger.valueOf(xs.size())) >= 0) return xs;
    List<A> out = new ArrayList<>(xs);
    out.set(i.intValue(), v);
    return Collections.unmodifiableList(out);
  }

  /** `List.sum` on `Nat`/`Int`. */
  public static BigInteger sum(List<BigInteger> xs) {
    BigInteger acc = BigInteger.ZERO;
    for (BigInteger x : xs) acc = acc.add(x);
    return acc;
  }

  /** `List.take n xs`. */
  public static <A> List<A> take(BigInteger n, List<A> xs) {
    return n.compareTo(BigInteger.valueOf(xs.size())) >= 0 ? xs : xs.subList(0, n.intValue());
  }

  /** `List.drop n xs`. */
  public static <A> List<A> drop(BigInteger n, List<A> xs) {
    return n.compareTo(BigInteger.valueOf(xs.size())) >= 0 ? List.of() : xs.subList(n.intValue(), xs.size());
  }

  /** `List.zip xs ys`: pairs up to the shorter length. */
  public static <A, B> List<Pair<A, B>> zip(List<A> xs, List<B> ys) {
    return zipWith(Pair::new, xs, ys);
  }

  /** `List.zipWith f xs ys`: up to the shorter length. */
  public static <A, B, C> List<C> zipWith(BiFunction<A, B, C> f, List<A> xs, List<B> ys) {
    int n = Math.min(xs.size(), ys.size());
    List<C> out = new ArrayList<>(n);
    for (int i = 0; i < n; i++) out.add(f.apply(xs.get(i), ys.get(i)));
    return Collections.unmodifiableList(out);
  }

  /** `List.partition p xs`: (elements satisfying `p`, the rest), order kept. */
  public static <A> Pair<List<A>, List<A>> partition(Function<A, Boolean> p, List<A> xs) {
    List<A> yes = new ArrayList<>();
    List<A> no = new ArrayList<>();
    for (A x : xs) (p.apply(x) ? yes : no).add(x);
    return new Pair<>(Collections.unmodifiableList(yes), Collections.unmodifiableList(no));
  }

  /** Code that Lean proved unreachable: {@code throw Rt.unreachable();}. */
  public static IllegalStateException unreachable() {
    return new IllegalStateException("leanto: unreachable code was reached");
  }
}
