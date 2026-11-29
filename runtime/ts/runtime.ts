// leanto runtime for TypeScript. Copied next to generated code by `leanto gen`.
//
// Only the operations whose JavaScript behaviour differs from Lean's live here
// (docs/design.md §3.4); everything else prints as a native operator or method.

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

/** A `Char` is a string of one code point. `Char.ofNat`: `"\0"` unless `n`
is a Unicode scalar value (not a surrogate, at most U+10FFFF). */
export function charOfNat(n: bigint): string {
  return (n < 0xD800n || (0xDFFFn < n && n <= 0x10FFFFn)) ? String.fromCodePoint(Number(n)) : "\0";
}

/** `<` on `Char` compares code points; `<` on JS strings compares UTF-16
units, which orders U+E000–U+FFFF above astral characters. */
export function charLt(a: string, b: string): boolean {
  return a.codePointAt(0)! < b.codePointAt(0)!;
}

export function charLe(a: string, b: string): boolean {
  return a.codePointAt(0)! <= b.codePointAt(0)!;
}

/** `s₁ < s₂`: lexicographic by code point (JS's `<` compares UTF-16 units,
which puts U+E000–U+FFFF above astral characters). */
export function stringLt(a: string, b: string): boolean {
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

/** `String.splitOn`: an empty separator gives `[s]`; otherwise the leftmost
non-overlapping occurrences, like `String.prototype.split`. */
export function splitOn(s: string, sep: string): readonly string[] {
  return sep === "" ? [s] : s.split(sep);
}

/** `panic!`, `get!`, `xs[i]!` out of range: like Lean, print the message and
go on with the type's `default`. */
export function panic<A>(msg: string, d: A): A {
  console.error(msg);
  return d;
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

/** `List.foldr f init xs`: from the right, without recursion. */
export function foldr<A, B>(f: (a: A, b: B) => B, init: B, xs: readonly A[]): B {
  let acc = init;
  for (let i = xs.length - 1; i >= 0; i--) acc = f(xs[i]!, acc);
  return acc;
}

/** `List.mapIdx`/`Array.mapIdx`: `f` gets each element's index. */
export function mapIdx<A, B>(f: (i: bigint, a: A) => B, xs: readonly A[]): readonly B[] {
  return xs.map((x, i) => f(BigInt(i), x));
}

/** `List.zipIdx xs n`: each element with its index plus `n`. */
export function zipIdx<A>(xs: readonly A[], n: bigint): readonly (readonly [A, bigint])[] {
  return xs.map((x, i) => [x, BigInt(i) + n] as const);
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

/** `Array.eraseIdx!`: out of range, Lean panics (a message, then continues)
and returns `default`, the empty array; here it returns the empty array. */
export function eraseIdxBang<A>(xs: readonly A[], i: bigint): readonly A[] {
  return i < BigInt(xs.length) ? eraseIdx(xs, i) : [];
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

// `Std.HashMap` and `Std.HashSet` (a map to `undefined`). Keys compare by
// value: builtin keys are `bigint`, `string` or `boolean`, which `Map`
// compares by value already; keys that are objects (pairs, structures) go
// into a `ValueMap`. Every update returns a new map; the argument is never
// modified.

/** A canonical string for a key: equal exactly when the keys are equal values. */
function keyOf(v: unknown): string {
  switch (typeof v) {
    case "bigint": return `${v}n`;
    case "string": return JSON.stringify(v);
    case "boolean": return v ? "t" : "f";
    case "undefined": return "u";
    case "number": return `${v}`;
    default:
      if (v === null) return "z";
      if (Array.isArray(v)) return `[${v.map(keyOf).join(",")}]`;
      return `{${Object.keys(v as object).sort().map((k) =>
        `${JSON.stringify(k)}:${keyOf((v as Record<string, unknown>)[k])}`).join(",")}}`;
  }
}

/** A `Map` whose keys compare by value (`keyOf`): it stores the first key
object of each value and finds it again from any equal one. */
export class ValueMap<K, V> extends Map<K, V> {
  readonly #keys = new Map<string, K>();

  constructor(entries?: Iterable<readonly [K, V]>) {
    super();
    if (entries !== undefined) for (const [k, v] of entries) this.set(k, v);
  }

  override get(k: K): V | undefined {
    const c = this.#keys.get(keyOf(k));
    return c === undefined ? undefined : super.get(c);
  }

  override has(k: K): boolean {
    return this.#keys.has(keyOf(k));
  }

  override set(k: K, v: V): this {
    // `super()` adds nothing, so `#keys` exists whenever `set` runs
    const s = keyOf(k);
    const c = this.#keys.get(s);
    if (c === undefined) this.#keys.set(s, k);
    return super.set(c === undefined ? k : c, v);
  }

  override delete(k: K): boolean {
    const s = keyOf(k);
    const c = this.#keys.get(s);
    if (c === undefined) return false;
    this.#keys.delete(s);
    return super.delete(c);
  }

  override clear(): void {
    this.#keys.clear();
    super.clear();
  }
}

/** A modifiable copy of `m` that compares keys by value when `m` does or a
key about to be added is an object. */
function copyMap<K, V>(m: ReadonlyMap<K, V>, ...keys: K[]): Map<K, V> {
  if (m instanceof ValueMap || keys.some((k) => typeof k === "object" && k !== null)) {
    return new ValueMap(m);
  }
  return new Map(m);
}

/** A map from host entries; use it for maps whose keys are objects. */
export function mapOf<K, V>(entries: Iterable<readonly [K, V]>): ReadonlyMap<K, V> {
  return mapInsertMany(new Map<K, V>(), [...entries]);
}

export function mapEmpty<K, V>(): ReadonlyMap<K, V> {
  return new Map<K, V>();
}

export function mapInsert<K, V>(m: ReadonlyMap<K, V>, k: K, v: V): ReadonlyMap<K, V> {
  const out = copyMap(m, k);
  out.set(k, v);
  return out;
}

export function mapInsertIfNew<K, V>(m: ReadonlyMap<K, V>, k: K, v: V): ReadonlyMap<K, V> {
  return m.has(k) ? m : mapInsert(m, k, v);
}

/** `m.getD k d`; correct for any `V`, including nullable ones. */
export function mapGetD<K, V>(m: ReadonlyMap<K, V>, k: K, d: V): V {
  return m.has(k) ? (m.get(k) as V) : d;
}

export function mapErase<K, V>(m: ReadonlyMap<K, V>, k: K): ReadonlyMap<K, V> {
  if (!m.has(k)) return m;
  const out = copyMap(m);
  out.delete(k);
  return out;
}

/** `m.alter k f`. `V` is never nullable (leanto rejects nested `Option`). */
export function mapAlter<K, V>(m: ReadonlyMap<K, V>, k: K, f: (v: V | null) => V | null): ReadonlyMap<K, V> {
  const v = f(m.has(k) ? (m.get(k) as V) : null);
  return v === null ? mapErase(m, k) : mapInsert(m, k, v);
}

export function mapModify<K, V>(m: ReadonlyMap<K, V>, k: K, f: (v: V) => V): ReadonlyMap<K, V> {
  return m.has(k) ? mapInsert(m, k, f(m.get(k) as V)) : m;
}

/** `m₁ ∪ m₂`: on a key in both, the value from `m₂`. */
export function mapUnion<K, V>(a: ReadonlyMap<K, V>, b: ReadonlyMap<K, V>): ReadonlyMap<K, V> {
  if (b.size === 0) return a;
  const out = b instanceof ValueMap ? new ValueMap(a) : copyMap(a);
  for (const [k, v] of b) out.set(k, v);
  return out;
}

/** `m₁ ∩ m₂`: the entries of `m₁` whose key is in `m₂`. */
export function mapInter<K, V>(a: ReadonlyMap<K, V>, b: ReadonlyMap<K, V>): ReadonlyMap<K, V> {
  return mapFilter((k: K) => b.has(k), a);
}

/** `m₁ \ m₂`: the entries of `m₁` whose key is not in `m₂`. */
export function mapDiff<K, V>(a: ReadonlyMap<K, V>, b: ReadonlyMap<K, V>): ReadonlyMap<K, V> {
  return mapFilter((k: K) => !b.has(k), a);
}

/** `m.filter f` (and `HashSet.filter`, whose `f` ignores the `Unit` value). */
export function mapFilter<K, V>(f: (k: K, v: V) => boolean, m: ReadonlyMap<K, V>): ReadonlyMap<K, V> {
  const out = m instanceof ValueMap ? new ValueMap<K, V>() : new Map<K, V>();
  for (const [k, v] of m) if (f(k, v)) out.set(k, v);
  return out;
}

export function mapAll<K, V>(m: ReadonlyMap<K, V>, f: (k: K, v: V) => boolean): boolean {
  for (const [k, v] of m) if (!f(k, v)) return false;
  return true;
}

export function mapAny<K, V>(m: ReadonlyMap<K, V>, f: (k: K, v: V) => boolean): boolean {
  for (const [k, v] of m) if (f(k, v)) return true;
  return false;
}

/** `HashMap.ofList`/`insertMany`: on a repeated key, the last value. */
export function mapInsertMany<K, V>(m: ReadonlyMap<K, V>, kvs: readonly (readonly [K, V])[]): ReadonlyMap<K, V> {
  if (kvs.length === 0) return m;
  const out = copyMap(m, kvs[0]![0]);
  for (const [k, v] of kvs) out.set(k, v);
  return out;
}

export function mapOfList<K, V>(kvs: readonly (readonly [K, V])[]): ReadonlyMap<K, V> {
  return mapInsertMany(new Map<K, V>(), kvs);
}

export function setOfList<K>(xs: readonly K[]): ReadonlyMap<K, undefined> {
  return setInsertMany(new Map<K, undefined>(), xs);
}

/** `HashSet.ofList`/`insertMany`. */
export function setInsertMany<K>(m: ReadonlyMap<K, undefined>, xs: readonly K[]): ReadonlyMap<K, undefined> {
  if (xs.length === 0) return m;
  const out = copyMap(m, xs[0]!);
  for (const x of xs) out.set(x, undefined);
  return out;
}

/** `s₁ == s₂` on sets: the same elements. */
export function setEq<K>(a: ReadonlyMap<K, undefined>, b: ReadonlyMap<K, undefined>): boolean {
  if (a.size !== b.size) return false;
  for (const k of a.keys()) if (!b.has(k)) return false;
  return true;
}

// `Array` functions with a `start`/`stop` range: `stop` is clamped to the
// size, and an empty range does nothing.

export function arrayFoldl<A, B>(f: (b: B, a: A) => B, init: B, xs: readonly A[], start: bigint, stop: bigint): B {
  const end = Math.min(Number(stop), xs.length);
  let acc = init;
  for (let i = Number(start); i < end; i++) acc = f(acc, xs[i]!);
  return acc;
}

export function arrayAny<A>(xs: readonly A[], p: (a: A) => boolean, start: bigint, stop: bigint): boolean {
  const end = Math.min(Number(stop), xs.length);
  for (let i = Number(start); i < end; i++) if (p(xs[i]!)) return true;
  return false;
}

export function arrayAll<A>(xs: readonly A[], p: (a: A) => boolean, start: bigint, stop: bigint): boolean {
  return !arrayAny(xs, (a) => !p(a), start, stop);
}

export function arrayFilter<A>(p: (a: A) => boolean, xs: readonly A[], start: bigint, stop: bigint): readonly A[] {
  const end = Math.min(Number(stop), xs.length);
  const out: A[] = [];
  for (let i = Number(start); i < end; i++) if (p(xs[i]!)) out.push(xs[i]!);
  return out;
}

/** `Array.modify`: out of range leaves the array unchanged. */
export function arrayModify<A>(xs: readonly A[], i: bigint, f: (a: A) => A): readonly A[] {
  if (i >= BigInt(xs.length)) return xs;
  const out = xs.slice();
  out[Number(i)] = f(xs[Number(i)]!);
  return out;
}

export function arrayGetD<A>(xs: readonly A[], i: bigint, d: A): A {
  return i < BigInt(xs.length) ? xs[Number(i)]! : d;
}

/** `List.mergeSort`, the same algorithm as Lean's (so the result is the same
even when `le` is not a total preorder): split after `(n + 1) / 2`, merge
taking from the left when `le x y`. Stable. */
export function mergeSort<A>(xs: readonly A[], le: (a: A, b: A) => boolean): readonly A[] {
  if (xs.length < 2) return xs;
  const mid = Math.floor((xs.length + 1) / 2);
  const l = mergeSort(xs.slice(0, mid), le);
  const r = mergeSort(xs.slice(mid), le);
  const out: A[] = [];
  let i = 0;
  let j = 0;
  while (i < l.length && j < r.length) {
    if (le(l[i]!, r[j]!)) out.push(l[i++]!);
    else out.push(r[j++]!);
  }
  while (i < l.length) out.push(l[i++]!);
  while (j < r.length) out.push(r[j++]!);
  return out;
}

/** Code that Lean proved unreachable. */
export function unreachable(): never {
  throw new Error("leanto: unreachable code was reached");
}

// ---------------------------------------------------------------------------
// Values at the boundary with app code. Generated code works on `bigint` for
// `Nat`/`Int`/`UIntN`; these convert to and from the `number`s and strings an
// app usually has, and throw instead of silently losing precision.

/** A `Nat` from app input: a non-negative safe integer `number`, a
non-negative `bigint`, or a string of decimal digits. Throws a `RangeError`
on anything else (negative, fractional, `NaN`, above
`Number.MAX_SAFE_INTEGER` as a `number`, malformed strings). */
export function nat(n: number | bigint | string): bigint {
  const b = int(n);
  if (b < 0n) throw new RangeError(`leanto: expected a natural number, got ${String(n)}`);
  return b;
}

/** An `Int` from app input: a safe integer `number`, a `bigint`, or a string
of decimal digits with an optional `-`. Throws a `RangeError` otherwise. */
export function int(n: number | bigint | string): bigint {
  switch (typeof n) {
    case "bigint": return n;
    case "number":
      if (!Number.isSafeInteger(n)) {
        throw new RangeError(`leanto: expected a safe integer, got ${n} (pass a bigint or a string for larger values)`);
      }
      return BigInt(n);
    case "string":
      if (!/^-?[0-9]+$/.test(n)) throw new RangeError(`leanto: expected decimal digits, got ${JSON.stringify(n)}`);
      return BigInt(n);
    default:
      throw new RangeError(`leanto: expected a number, bigint or string, got ${typeof n}`);
  }
}

/** A `bigint` as a `number`, for app code (array indices, UI, JSON numbers).
Throws a `RangeError` outside `±Number.MAX_SAFE_INTEGER`, where `Number(b)`
would round. */
export function toNumber(b: bigint): number {
  if (b > BigInt(Number.MAX_SAFE_INTEGER) || b < -BigInt(Number.MAX_SAFE_INTEGER)) {
    throw new RangeError(`leanto: ${b} is outside the safe integer range of number`);
  }
  return Number(b);
}
