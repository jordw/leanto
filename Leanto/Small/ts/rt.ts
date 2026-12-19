// What generated TypeScript calls. One function per operation that has no
// operator of its own. `jop` (Leanto/Small/JS.lean) says what each does, line by line;
// Leanto/Small/ToJSOps.lean proves that equal to the operation of Leanto/Small/Core.lean.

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
  let i = 0;
  let j = 0;
  while (i < a.length && j < b.length) {
    const x = a.codePointAt(i)!;
    const y = b.codePointAt(j)!;
    if (x !== y) return x < y;
    i += x > 0xffff ? 2 : 1;
    j += y > 0xffff ? 2 : 1;
  }
  return i >= a.length && j < b.length;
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
/** The pieces of JSON text (Leanto/Small/JsonText.lean); `["!"]` if a string is malformed. */
export function jsonTokens(text: string): List<string> {
  const malformed = { head: "!", tail: null };
  const out: string[] = [];
  const n = text.length;
  for (let i = 0; i < n; ) {
    const c = text.charCodeAt(i);
    if (c === 34) {
      let j = i + 1;
      let escapes = false;
      for (let d; (d = text.charCodeAt(j)) !== 34; j++) {
        if (!(d >= 32)) return malformed; // a control character, or the end
        if (d === 92) {
          escapes = true;
          j++;
        }
      }
      let s = text.slice(i + 1, j);
      if (escapes) {
        try {
          s = JSON.parse(text.slice(i, j + 1)) as string;
        } catch {
          return malformed;
        }
        if (/[\uD800-\uDFFF]/u.test(s)) return malformed;
      }
      out.push('"', s);
      i = j + 1;
    } else if (c === 32 || c === 10 || c === 13 || c === 9) i++;
    else if (jsonPunct(c)) out.push(text[i++]!);
    else {
      let j = i + 1;
      for (let d; j < n && (d = text.charCodeAt(j)) !== 34 && d !== 32 && d !== 10 && d !== 13 && d !== 9 && !jsonPunct(d); ) j++;
      out.push(text.slice(i, j));
      i = j;
    }
  }
  let r: List<string> = null;
  for (let i = out.length - 1; i >= 0; i--) r = { head: out[i]!, tail: r };
  return r;
}
/** `,` `:` `{` `}` `[` `]` */
function jsonPunct(c: number): boolean {
  return c === 44 || c === 58 || c === 123 || c === 125 || c === 91 || c === 93;
}
export function jsonQuote(s: string): string {
  return JSON.stringify(s);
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

export function arrOfList<A>(l: List<A>): readonly A[] {
  const r: A[] = [];
  for (; l !== null; l = l.tail) r.push(l.head);
  return r;
}
/** `xs` backwards, then `ys`. */
export function listRevAppend<A>(xs: List<A>, ys: List<A>): List<A> {
  for (; xs !== null; xs = xs.tail) ys = { head: xs.head, tail: ys };
  return ys;
}
export function arrToList<A>(xs: readonly A[]): List<A> {
  let r: List<A> = null;
  for (let i = xs.length - 1; i >= 0; i--) r = { head: xs[i]!, tail: r };
  return r;
}

/** A map, a balanced tree: `null` is empty. Its functions are generated from Leanto/Small/Lib.lean. */
export type Map<K, V> = null | {
  readonly size: bigint; readonly key: K; readonly val: V; readonly left: Map<K, V>; readonly right: Map<K, V>;
};
/** A set: a map's keys, in order. */
export interface Set<A> { readonly tree: Map<A, boolean> }

/** Boundary conversions (host arrays ⇄ core lists), used by the printed
wrappers around exported functions whose signatures mention `List`. */
export function listOfArray<A, B>(xs: readonly A[], f: (a: A) => B): List<B> {
  let out: List<B> = null;
  for (let i = xs.length - 1; i >= 0; i--) out = { head: f(xs[i]!), tail: out };
  return out;
}
export function arrayOfList<A, B>(xs: List<A>, f: (a: A) => B): B[] {
  const out: B[] = [];
  for (let l = xs; l !== null; l = l.tail) out.push(f(l.head));
  return out;
}
