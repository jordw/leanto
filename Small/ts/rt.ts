// What generated TypeScript calls. One function per operation that has no
// operator of its own; each is to be proved equal to the operation (Small/Core.lean).

/** A list: `null` is empty. */
export type List<A> = null | { readonly head: A; readonly tail: List<A> };
/** An optional value whose value can itself be `null`. */
export type Boxed<A> = null | { readonly val: A };

export function natSub(a: bigint, b: bigint): bigint { return a > b ? a - b : 0n; }
export function natDiv(a: bigint, b: bigint): bigint { return b === 0n ? 0n : a / b; }
export function natMod(a: bigint, b: bigint): bigint { return b === 0n ? a : a % b; }

/** Euclidean: the remainder is never negative. By zero: zero. */
export function intDiv(a: bigint, b: bigint): bigint {
  if (b === 0n) return 0n;
  const q = a / b;
  return a % b >= 0n ? q : b > 0n ? q - 1n : q + 1n;
}
/** By zero: the dividend. */
export function intMod(a: bigint, b: bigint): bigint {
  if (b === 0n) return a;
  const r = a % b;
  return r >= 0n ? r : b > 0n ? r + b : r - b;
}
export function intToNat(a: bigint): bigint { return a < 0n ? 0n : a; }

// 8 to 32 bits are numbers, 64 bits are bigints.
export function uOfNat8(a: bigint): number { return Number(BigInt.asUintN(8, a)); }
export function uOfNat16(a: bigint): number { return Number(BigInt.asUintN(16, a)); }
export function uOfNat32(a: bigint): number { return Number(BigInt.asUintN(32, a)); }
export function uOfNat64(a: bigint): bigint { return BigInt.asUintN(64, a); }
export function uAdd8(a: number, b: number): number { return (a + b) & 0xff; }
export function uAdd16(a: number, b: number): number { return (a + b) & 0xffff; }
export function uAdd32(a: number, b: number): number { return (a + b) >>> 0; }
export function uAdd64(a: bigint, b: bigint): bigint { return BigInt.asUintN(64, a + b); }
export function uSub8(a: number, b: number): number { return (a - b) & 0xff; }
export function uSub16(a: number, b: number): number { return (a - b) & 0xffff; }
export function uSub32(a: number, b: number): number { return (a - b) >>> 0; }
export function uSub64(a: bigint, b: bigint): bigint { return BigInt.asUintN(64, a - b); }
export function uMul8(a: number, b: number): number { return (a * b) & 0xff; }
export function uMul16(a: number, b: number): number { return Math.imul(a, b) & 0xffff; }
export function uMul32(a: number, b: number): number { return Math.imul(a, b) >>> 0; }
export function uMul64(a: bigint, b: bigint): bigint { return BigInt.asUintN(64, a * b); }
export function uXor8(a: number, b: number): number { return a ^ b; }
export function uXor16(a: number, b: number): number { return a ^ b; }
export function uXor32(a: number, b: number): number { return (a ^ b) >>> 0; }
export function uXor64(a: bigint, b: bigint): bigint { return a ^ b; }
export function uShr8(a: number, b: number): number { return a >>> (b & 7); }
export function uShr16(a: number, b: number): number { return a >>> (b & 15); }
export function uShr32(a: number, b: number): number { return a >>> (b & 31); }
export function uShr64(a: bigint, b: bigint): bigint { return a >> (b & 63n); }

/** By code points, as Lean compares strings; `<` compares UTF-16 units. */
export function strLt(a: string, b: string): boolean {
  const n = Math.min(a.length, b.length);
  for (let i = 0; i < n; i++) {
    const x = a.charCodeAt(i);
    const y = b.charCodeAt(i);
    if (x !== y) {
      // a surrogate stands for a code point above every other unit's
      const sx = x >= 0xd800 && x < 0xe000;
      const sy = y >= 0xd800 && y < 0xe000;
      return sx === sy ? x < y : sy;
    }
  }
  return a.length < b.length;
}
export function strChars(s: string): List<number> {
  let r: List<number> = null;
  const cs = Array.from(s);
  for (let i = cs.length - 1; i >= 0; i--) r = { head: cs[i]!.codePointAt(0)!, tail: r };
  return r;
}
export function strOfChars(cs: List<number>): string {
  let r = "";
  for (let l = cs; l !== null; l = l.tail) r += String.fromCodePoint(l.head);
  return r;
}
/** Not a character: the character 0. */
export function charOfNat(n: bigint): number {
  return n < 0xd800n || (n > 0xdfffn && n < 0x110000n) ? Number(n) : 0;
}

export function arrSet<A>(xs: readonly A[], i: bigint, x: A): readonly A[] {
  const r = xs.slice();
  r[Number(i)] = x;
  return r;
}

/** Entries in key order. */
export type Map<K, V> = readonly (readonly [K, V])[];
function lt(a: bigint | string, b: bigint | string): boolean {
  return typeof a === "string" ? strLt(a, b as string) : a < (b as bigint);
}
/** The first entry whose key is not below `k`. */
function at<K extends bigint | string, V>(m: Map<K, V>, k: K): number {
  let lo = 0;
  let hi = m.length;
  while (lo < hi) {
    const mid = (lo + hi) >>> 1;
    if (lt(m[mid]![0], k)) lo = mid + 1;
    else hi = mid;
  }
  return lo;
}
export function mapEmpty<K, V>(): Map<K, V> { return []; }
export function mapGet<K extends bigint | string, V>(m: Map<K, V>, k: K): V | null {
  const e = m[at(m, k)];
  return e !== undefined && e[0] === k ? e[1] : null;
}
export function mapInsert<K extends bigint | string, V>(m: Map<K, V>, k: K, v: V): Map<K, V> {
  const i = at(m, k);
  const e = m[i];
  return [...m.slice(0, i), [k, v], ...m.slice(e !== undefined && e[0] === k ? i + 1 : i)];
}
export function mapErase<K extends bigint | string, V>(m: Map<K, V>, k: K): Map<K, V> {
  const i = at(m, k);
  const e = m[i];
  return e !== undefined && e[0] === k ? [...m.slice(0, i), ...m.slice(i + 1)] : m;
}
export function mapSize<K, V>(m: Map<K, V>): bigint { return BigInt(m.length); }
export function mapToList<K, V>(m: Map<K, V>): List<readonly [K, V]> {
  let r: List<readonly [K, V]> = null;
  for (let i = m.length - 1; i >= 0; i--) r = { head: m[i]!, tail: r };
  return r;
}
