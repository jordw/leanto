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

/** `String.length` counts Unicode code points, not UTF-16 units. */
export function strLength(s: string): bigint {
  let n = 0n;
  for (const _ of s) n++;
  return n;
}

/** Code that Lean proved unreachable. */
export function unreachable(): never {
  throw new Error("leanto: unreachable code was reached");
}
