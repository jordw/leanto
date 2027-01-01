// What generated TypeScript calls. One function per operation that has no
// operator of its own. `jop` (Leanto/Verification/JS.lean) says what each does, line by line;
// Leanto/Verification/ToJSOps.lean proves that equal to the operation of Leanto/Core/Core.lean.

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
export function uMul8(a: number, b: number): number { return Math.imul(a, b) & 0xff; }
export function uMul16(a: number, b: number): number { return Math.imul(a, b) & 0xffff; }
export function uMul32(a: number, b: number): number { return Math.imul(a, b) >>> 0; }
export function uMul64(a: bigint, b: bigint): bigint { return BigInt.asUintN(64, a * b); }
export function uXor8(a: number, b: number): number { return (a ^ b) >>> 0; }
export function uXor16(a: number, b: number): number { return (a ^ b) >>> 0; }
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
    i = i + (x > 0xffff ? 2 : 1);
    j = j + (y > 0xffff ? 2 : 1);
  }
  return i >= a.length && j < b.length;
}
export function strChars(s: string): List<number> {
  let r: List<number> = null;
  const cs = Array.from(s);
  let i = cs.length;
  while (i > 0) {
    i = i - 1;
    r = { head: cs[i]!.codePointAt(0)!, tail: r };
  }
  return r;
}
export function strOfChars(cs: List<number>): string {
  let r = "";
  while (cs !== null) {
    r = r + String.fromCodePoint(cs.head);
    cs = cs.tail;
  }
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

export function arrOfList<A>(l: List<A>): readonly A[] {
  const r: A[] = [];
  while (l !== null) {
    r.push(l.head);
    l = l.tail;
  }
  return r;
}
/** `xs` backwards, then `ys`. */
export function listRevAppend<A>(xs: List<A>, ys: List<A>): List<A> {
  while (xs !== null) {
    ys = { head: xs.head, tail: ys };
    xs = xs.tail;
  }
  return ys;
}
export function arrToList<A>(xs: readonly A[]): List<A> {
  let r: List<A> = null;
  let i = xs.length;
  while (i > 0) {
    i = i - 1;
    r = { head: xs[i]!, tail: r };
  }
  return r;
}

/** A map, a balanced tree: `null` is empty. Its functions are generated from Leanto/Core/Lib.lean. */
export type Map<K, V> = null | {
  readonly size: bigint; readonly key: K; readonly val: V; readonly left: Map<K, V>; readonly right: Map<K, V>;
};
/** A set: a map's keys, in order. */
export interface Set<A> { readonly tree: Map<A, boolean> }

/** Boundary conversions (host arrays ⇄ core lists), used by the printed
wrappers around exported functions whose signatures mention `List`. */
export function listOfArray<A, B>(xs: readonly A[], f: (a: A) => B): List<B> {
  let out: List<B> = null;
  let i = xs.length;
  while (i > 0) {
    i = i - 1;
    out = { head: f(xs[i]!), tail: out };
  }
  return out;
}
export function arrayOfList<A, B>(xs: List<A>, f: (a: A) => B): B[] {
  const out: B[] = [];
  while (xs !== null) {
    out.push(f(xs.head));
    xs = xs.tail;
  }
  return out;
}

// Whether something is what its type says. What a caller passes is checked where it comes in, and what a host function returns
// where it is called: a value of the wrong type is an error, not an answer.
export function isNat(v: unknown): boolean { return typeof v === "bigint" && v >= 0n; }
export function isInt(v: unknown): boolean { return typeof v === "bigint"; }
export function isBool(v: unknown): boolean { return typeof v === "boolean"; }
export function isStr(v: unknown): boolean {
  if (typeof v !== "string") return false;
  let i = 0;
  while (i < v.length) {
    const c = v.codePointAt(i)!;
    if (c >= 0xd800 && c <= 0xdfff) return false;
    i = i + (c > 0xffff ? 2 : 1);
  }
  return true;
}
export function isChar(v: unknown): boolean {
  return typeof v === "number" && Number.isInteger(v) && v >= 0 && v <= 0x10ffff && (v < 0xd800 || v > 0xdfff);
}
function isU(max: number, v: unknown): boolean { return typeof v === "number" && Number.isInteger(v) && v >= 0 && v <= max; }
export function isU8(v: unknown): boolean { return isU(0xff, v); }
export function isU16(v: unknown): boolean { return isU(0xffff, v); }
export function isU32(v: unknown): boolean { return isU(0xffffffff, v); }
export function isU64(v: unknown): boolean { return typeof v === "bigint" && v >= 0n && v < 0x10000000000000000n; }

// What the functions of a program gave isn't asked about again: `made` leaves a mark on it, a private field, which is in no copy of it, in no
// JSON and in no comparison; `asked` finds it. (A constructor that returns an object has the fields of its class put on that object.) And it
// freezes it, with all that is in it: what was true of it stays true, and a host that changes it is told so by JavaScript.
class Given { constructor(v: object) { return v; } }
/** What the host froze can't have the mark: the types of those, and the ones that `freeze` went through. */
const types = new WeakMap<object, string>(), gone = new WeakSet<object>();
class Made extends Given {
  #type = "";
  /** Whether anything has a mark. */
  static any = false;
  static mark(v: object, type: string): void {
    Made.any = true;
    Made.freeze(v);
    if (#type in v) v.#type = type;
    else types.set(v, type);
  }
  static is(v: object, type: string): boolean { return #type in v ? v.#type === type : types.get(v) === type; }
  static freeze(v: object): void {
    const todo = [v];
    for (let x = todo.pop(); x !== undefined; x = todo.pop()) {
      // (what has the mark is frozen)
      if (#type in x) continue;
      if (Object.isExtensible(x)) {
        new Made(x);
      } else {
        // frozen by the host, and perhaps not what is in it
        if (gone.has(x)) continue;
        gone.add(x);
      }
      if (Array.isArray(x)) {
        for (const y of x) if (typeof y === "object" && y !== null) todo.push(y);
      } else {
        for (const k in x) {
          const y = (x as Record<string, unknown>)[k];
          if (typeof y === "object" && y !== null) todo.push(y);
        }
      }
      Object.freeze(x);
    }
  }
}
/** `v`; each of `parts` is the way to a part of it, `""`, `"0.state"` or `"ok/state"` (of an `ok` alone), and that part's type. */
export function made<T>(v: T, ...parts: readonly (readonly [string, string])[]): T {
  for (const [path, type] of parts) {
    let x: any = v;
    if (path !== "") for (const step of path.split(".")) {
      const i = step.indexOf("/");
      x = i < 0 || x?.tag === step.slice(0, i) ? x?.[step.slice(i + 1)] : undefined;
    }
    if (typeof x === "object" && x !== null) {
      Made.mark(x, type);
    }
  }
  return v;
}
/** Whether `v` is of a type: `made` said so, or `is` does. */
export function asked(type: string, v: unknown, is: (v: any) => boolean): boolean {
  return Made.any && typeof v === "object" && v !== null && Made.is(v, type) || is(v);
}

export function refused(place: string, want: string, v: unknown): never {
  let got: string = typeof v;
  if (v === null) {
    got = "null";
  } else if (typeof v === "string") {
    got = `string: ${JSON.stringify(v.slice(0, 80))}`;
  } else if (typeof v === "object") {
    got = Array.isArray(v) ? "an array" : "an object";
    try {
      const text = JSON.stringify(v, (_, x) => typeof x === "bigint" ? `${x}n` : x === undefined ? "undefined" : x);
      got += `: ${text.length > 80 ? `${text.slice(0, 80)}…` : text}`;
    } catch {
      // (it has no JSON)
    }
  } else if (v !== undefined) {
    got += `: ${String(v).slice(0, 80)}`;
  }
  throw new TypeError(`${place}: expected ${want}, got ${got}`);
}
function hostFail(want: string, v: unknown): never { return refused("a callback's result", want, v); }
export function hostNat(v: bigint): bigint { return isNat(v) ? v : hostFail("a bigint, not negative", v); }
export function hostInt(v: bigint): bigint { return isInt(v) ? v : hostFail("a bigint", v); }
export function hostBool(v: boolean): boolean { return isBool(v) ? v : hostFail("a boolean", v); }
export function hostStr(v: string): string { return isStr(v) ? v : hostFail("a string without half surrogate pairs", v); }
export function hostChar(v: number): number { return isChar(v) ? v : hostFail("a character's number", v); }
export function hostU8(v: number): number { return isU8(v) ? v : hostFail("a number from 0 to 255", v); }
export function hostU16(v: number): number { return isU16(v) ? v : hostFail("a number from 0 to 65535", v); }
export function hostU32(v: number): number { return isU32(v) ? v : hostFail("a number from 0 to 4294967295", v); }
export function hostU64(v: bigint): bigint { return isU64(v) ? v : hostFail("a bigint of 64 bits, not negative", v); }
