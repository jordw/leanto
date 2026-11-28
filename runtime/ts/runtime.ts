// leanto runtime for TypeScript. Copied next to generated code by `leanto gen`.
//
// Only the operations whose JavaScript behaviour differs from Lean's live here
// (plan.md §3.4); everything else prints as a native operator or method.

/** Lean's `Except ε α`, with the same shape as its JSON encoding. */
export type Except<E, A> = { readonly ok: A } | { readonly error: E };

/** `Nat` subtraction truncates at zero: `3 - 5 = 0`. */
export function natSub(a: bigint, b: bigint): bigint {
  return a > b ? a - b : 0n;
}

/** `Nat` division by zero is zero. */
export function natDiv(a: bigint, b: bigint): bigint {
  return b === 0n ? 0n : a / b;
}

/** `Nat` modulo zero is the dividend. */
export function natMod(a: bigint, b: bigint): bigint {
  return b === 0n ? a : a % b;
}

/** `Int` division is Euclidean (`Int.ediv`): the remainder is never
negative. Division by zero is zero. */
export function intDiv(a: bigint, b: bigint): bigint {
  if (b === 0n) return 0n;
  const q = a / b; // truncates toward zero
  if (a % b >= 0n) return q;
  return b > 0n ? q - 1n : q + 1n;
}

/** `Int` modulo (`Int.emod`): in `[0, |b|)`; modulo zero is the dividend. */
export function intMod(a: bigint, b: bigint): bigint {
  if (b === 0n) return a;
  const r = a % b; // has the sign of a
  if (r >= 0n) return r;
  return b > 0n ? r + b : r - b;
}

/** `Int.toNat`: negative values become 0. */
export function intToNat(a: bigint): bigint {
  return a < 0n ? 0n : a;
}

/** `Int.natAbs`. */
export function intNatAbs(a: bigint): bigint {
  return a < 0n ? -a : a;
}

/** `String.length` counts Unicode code points, not UTF-16 units. */
export function strLength(s: string): bigint {
  let n = 0n;
  for (const _ of s) n++;
  return n;
}

/** `List.zip`: pairs up to the shorter length. */
export function zip<A, B>(xs: readonly A[], ys: readonly B[]): readonly (readonly [A, B])[] {
  const n = Math.min(xs.length, ys.length);
  const out: (readonly [A, B])[] = [];
  for (let i = 0; i < n; i++) out.push([xs[i]!, ys[i]!] as const);
  return out;
}

/** `List.zipWith f xs ys`: up to the shorter length. */
export function zipWith<A, B, C>(f: (a: A, b: B) => C, xs: readonly A[], ys: readonly B[]): readonly C[] {
  const n = Math.min(xs.length, ys.length);
  const out: C[] = [];
  for (let i = 0; i < n; i++) out.push(f(xs[i]!, ys[i]!));
  return out;
}

/** `List.partition p xs`: (elements satisfying `p`, the rest), order kept. */
export function partition<A>(p: (a: A) => boolean, xs: readonly A[]): readonly [readonly A[], readonly A[]] {
  const yes: A[] = [];
  const no: A[] = [];
  for (const x of xs) (p(x) ? yes : no).push(x);
  return [yes, no] as const;
}

/** `List.replicate n a`. */
export function replicate<A>(n: bigint, a: A): readonly A[] {
  return Array.from({ length: Number(n) }, () => a);
}

/** `Option.map`. `A` and `B` are never nullable (leanto rejects nested `Option`). */
export function optionMap<A, B>(f: (a: A) => B, o: A | null): B | null {
  return o === null ? null : f(o);
}

export function max(a: bigint, b: bigint): bigint {
  return a < b ? b : a;
}

export function min(a: bigint, b: bigint): bigint {
  return a < b ? a : b;
}

/** `List.filterMap`. `B` is never nullable (leanto rejects nested `Option`). */
export function filterMap<A, B>(f: (a: A) => B | null, xs: readonly A[]): readonly B[] {
  const out: B[] = [];
  for (const x of xs) {
    const y = f(x);
    if (y !== null) out.push(y);
  }
  return out;
}

/** `List.eraseIdx`: out of range leaves the list unchanged. */
export function eraseIdx<A>(xs: readonly A[], i: bigint): readonly A[] {
  if (i >= BigInt(xs.length)) return xs;
  const out = xs.slice();
  out.splice(Number(i), 1);
  return out;
}

/** `List.range n` = `[0, …, n-1]`. */
export function range(n: bigint): readonly bigint[] {
  return Array.from({ length: Number(n) }, (_, i) => BigInt(i));
}

export function headD<A>(xs: readonly A[], d: A): A {
  return xs.length > 0 ? xs[0]! : d;
}

/** `xs[i]!`: out of range, Lean panics (a message, then continues) and returns
`default`; here it returns `default`. */
export function getBang<A>(inst: { readonly default: A }, xs: readonly A[], i: bigint): A {
  return i < BigInt(xs.length) ? xs[Number(i)]! : inst.default;
}

/** `Array.set!`: out of range leaves the array unchanged. */
export function arraySet<A>(xs: readonly A[], i: bigint, v: A): readonly A[] {
  if (i >= BigInt(xs.length)) return xs;
  const out = xs.slice();
  out[Number(i)] = v;
  return out;
}

/** Code that Lean proved unreachable. */
export function unreachable(): never {
  throw new Error("leanto: unreachable code was reached");
}
