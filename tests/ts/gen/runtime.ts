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

/** `String.contains` with a string pattern (the empty one occurs everywhere).
A UTF-16 match of well-formed text is a match of code points. */
export function strContains(s: string, p: string): boolean {
  return s.includes(p);
}

/* String positions (`String.Pos`): UTF-8 byte offsets, as in Lean. A JS
string is UTF-16, so the functions below read a UTF-8 copy of it, made once
and kept for the last 4 strings used (`utf8Of`) until the host's code
yields (a microtask), so that nothing stays held after the call; an ASCII
string, where a byte offset is a UTF-16 index, needs none. Lean's meaning
on any offset: mid-character and past the end too (docs/design.md §3.4). */

// through globalThis, as `utf8` below: no DOM or Node types needed; made on
// first use, so a program that never reads a position does not make them
const utf8Codecs = globalThis as unknown as {
  TextEncoder: new () => { encode(s: string): Uint8Array };
  TextDecoder: new () => { decode(u: Uint8Array): string };
};
let utf8Encoder: { encode(s: string): Uint8Array } | undefined;
let utf8Decoder: { decode(u: Uint8Array): string } | undefined;
function utf8Encode(s: string): Uint8Array {
  return (utf8Encoder ??= new utf8Codecs.TextEncoder()).encode(s);
}
function utf8Decode(u: Uint8Array): string {
  return (utf8Decoder ??= new utf8Codecs.TextDecoder()).decode(u);
}
/** The UTF-8 bytes of the strings used last, least recent first; `null`
for an ASCII one. Each is keyed by the string object last passed: an equal
string held elsewhere would be compared character by character on every
lookup. */
const utf8Cache = new Map<string, Uint8Array | null>();
let lastStr: string | undefined;
let lastUtf8: Uint8Array | null = null;
let forgetQueued = false;

/** Empties the cache: run once the host's synchronous code is done. */
function forgetUtf8(): void {
  utf8Cache.clear();
  lastStr = undefined;
  lastUtf8 = null;
  forgetQueued = false;
}

function utf8Of(s: string): Uint8Array | null {
  // the same object (or, once, an equal one, which then takes its place)
  if (s === lastStr) {
    lastStr = s;
    return lastUtf8;
  }
  let u = utf8Cache.get(s);
  if (u === undefined) {
    u = /^[\x00-\x7f]*$/.test(s) ? null : utf8Encode(s);
    if (utf8Cache.size >= 4) utf8Cache.delete(utf8Cache.keys().next().value as string);
    if (!forgetQueued) {
      forgetQueued = true;
      void Promise.resolve().then(forgetUtf8);
    }
  } else {
    utf8Cache.delete(s);
  }
  utf8Cache.set(s, u);
  lastStr = s;
  lastUtf8 = u;
  return u;
}

/** `String.utf8ByteSize`. */
export function strUtf8Size(s: string): bigint {
  const u = utf8Of(s);
  return BigInt(u === null ? s.length : u.length);
}

/** Whether byte `i` (below the size) starts a character. */
function charStart(u: Uint8Array | null, i: number): boolean {
  return u === null || (u[i]! & 0xC0) !== 0x80;
}

/** `String.Pos.Raw.isValid`: the end, or the start of a character. */
export function strIsValid(s: string, p: bigint): boolean {
  const u = utf8Of(s);
  const n = u === null ? s.length : u.length;
  return p === BigInt(n) || (p < BigInt(n) && charStart(u, Number(p)));
}

/** `String.Pos.Raw.get`: the character starting at byte `p`, else `'A'`. */
export function strGet(s: string, p: bigint): string {
  const u = utf8Of(s);
  const n = u === null ? s.length : u.length;
  if (p >= BigInt(n)) return "A";
  const i = Number(p);
  if (u === null) return s[i]!;
  const b = u[i]!;
  if ((b & 0xC0) === 0x80) return "A";
  const w = b < 0x80 ? 1 : b < 0xE0 ? 2 : b < 0xF0 ? 3 : 4;
  return utf8Decode(u.subarray(i, i + w));
}

/** `String.Pos.Raw.prev`: the start of the character before `p` (of the
one `p` is inside), `p - 1` past the end, `0` at `0`. */
export function strPrev(s: string, p: bigint): bigint {
  const u = utf8Of(s);
  const n = u === null ? s.length : u.length;
  if (p === 0n) return 0n;
  if (p > BigInt(n)) return p - 1n;
  let i = Number(p) - 1;
  while (i > 0 && !charStart(u, i)) i--;
  return BigInt(i);
}

/** `String.Pos.Raw.extract`: the bytes from `b` to `e`; nothing unless `b`
starts a character before `e`, and up to the end if `e` is not a position. */
export function strExtract(s: string, b: bigint, e: bigint): string {
  const u = utf8Of(s);
  const n = u === null ? s.length : u.length;
  if (b >= e || b >= BigInt(n) || !charStart(u, Number(b))) return "";
  const end = e < BigInt(n) && charStart(u, Number(e)) ? Number(e) : n;
  return u === null ? s.slice(Number(b), end) : utf8Decode(u.subarray(Number(b), end));
}

/** The character at byte `i` (a character start below the size). */
function charAt(s: string, u: Uint8Array | null, i: number): string {
  if (u === null) return s[i]!;
  const b = u[i]!;
  return utf8Decode(u.subarray(i, i + (b < 0x80 ? 1 : b < 0xE0 ? 2 : b < 0xF0 ? 3 : 4)));
}

/** `find?` and `Pos.find` with a `Char` or a predicate: the first position
at or after `q` (a valid one) whose character satisfies `p`. */
export function strFind(s: string, p: (c: string) => boolean, q: bigint): bigint | null {
  const u = utf8Of(s);
  const n = u === null ? s.length : u.length;
  for (let i = Number(q); i < n;) {
    const c = charAt(s, u, i);
    if (p(c)) return BigInt(i);
    i += u === null ? 1 : c.length === 2 ? 4 : c.codePointAt(0)! < 0x80 ? 1 : c.codePointAt(0)! < 0x800 ? 2 : 3;
  }
  return null;
}

/** `revFind?` and `Pos.revFind?`: the last position before `q` (a valid
one) whose character satisfies `p`. */
export function strRevFind(s: string, p: (c: string) => boolean, q: bigint): bigint | null {
  const u = utf8Of(s);
  for (let i = Number(q); i > 0;) {
    i--;
    while (i > 0 && !charStart(u, i)) i--;
    if (p(charAt(s, u, i))) return BigInt(i);
  }
  return null;
}

/** `find?` and `Pos.find` with a string: where `pat` first occurs at or
after `q` (a valid position; the empty string occurs at `q`). The host's
`indexOf`, linear, on the UTF-16 string: a UTF-16 match of well-formed text
is a match of code points, so of their UTF-8 bytes. On a non-ASCII string
the byte offset `q` becomes a UTF-16 index and the match's index a byte
offset again, by walking the characters between them: O(k + m) in all. */
export function strFindStr(s: string, pat: string, q: bigint): bigint | null {
  const u = utf8Of(s);
  const from = Number(q);
  if (u === null) {
    const i = s.indexOf(pat, from);
    return i < 0 ? null : BigInt(i);
  }
  // UTF-16 index of byte `from` (a character start): a 4-byte character is
  // two UTF-16 units, any other one
  let i16 = 0;
  for (let b = 0; b < from; b++) {
    const x = u[b]!;
    if ((x & 0xC0) !== 0x80) i16 += x >= 0xF0 ? 2 : 1;
  }
  const j16 = s.indexOf(pat, i16);
  if (j16 < 0) return null;
  // back to bytes: the UTF-8 size of the units from i16 to j16
  let at = from;
  for (let k = i16; k < j16; k++) {
    const c = s.charCodeAt(k);
    at += c < 0x80 ? 1 : c < 0x800 ? 2 : c >= 0xD800 && c < 0xDC00 ? 4 : c >= 0xDC00 && c < 0xE000 ? 0 : 3;
  }
  return BigInt(at);
}

/** `String.replace` with a string pattern: the leftmost non-overlapping
occurrences, left to right; an empty pattern matches before every code point
and at the end. `split`/`join`, not `replaceAll`, whose replacement reads
`$&` and the like. */
export function strReplace(s: string, p: string, r: string): string {
  if (p === "") return r + [...s].map((c) => c + r).join("");
  return s.split(p).join(r);
}

/** `String.toUTF8`: the string's UTF-8 bytes. TextEncoder through globalThis: a host project may
compile with no DOM or Node types ("types": []); every runtime leanto targets has it. */
export function utf8(s: string): bigint[] {
  return Array.from(utf8Encode(s), BigInt);
}

/** `panic!`, `get!`, `xs[i]!` out of range: like Lean, print the message and
go on with the type's `default`. */
export function panic<A>(msg: string, d: A): A {
  // Through globalThis: a host project may compile without Node's or the DOM's types ("types": []).
  (globalThis as { console?: { error(m: string): void } }).console?.error(msg);
  return d;
}

/** A `!` accessor (`xs[i]!`, `Array.set!`, …): when `ok` is false (out of
range), print Lean's panic message; the value is the accessor's own. */
export function panicUnless<A>(ok: boolean, msg: string, v: A): A {
  if (!ok) (globalThis as { console?: { error(m: string): void } }).console?.error(msg);
  return v;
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

/** `Option.map`, for `A` and `B` that are not nullable. */
export function optionMap<A, B>(f: (a: A) => B, o: A | null): B | null {
  return o === null ? null : f(o);
}

/**
 * `some v` of an `Option` whose argument can itself be `null` or `undefined`
 * (`Option (Option α)`, `Option Unit`): boxed, so that `some none` is
 * `{ some: null }` and `none` is `null`. Other `Option`s are not boxed.
 */
export type Some<A> = { readonly some: A };

/** `o.getD d` for a boxed `Option`. */
export function optionGetDBoxed<A>(o: Some<A> | null, d: A): A {
  return o === null ? d : o.some;
}

/** `Option.map` from a boxed `Option`. */
export function optionMapBoxedIn<A, B>(f: (a: A) => B, o: Some<A> | null): B | null {
  return o === null ? null : f(o.some);
}

/** `Option.map` to a boxed `Option`. */
export function optionMapBoxedOut<A, B>(f: (a: A) => B, o: A | null): Some<B> | null {
  return o === null ? null : { some: f(o) };
}

/** `Option.map` from a boxed `Option` to a boxed `Option`. */
export function optionMapBoxedBoth<A, B>(f: (a: A) => B, o: Some<A> | null): Some<B> | null {
  return o === null ? null : { some: f(o.some) };
}

/** `List.find?` on a list of nullable values. */
export function listFindBoxed<A>(p: (a: A) => boolean, xs: readonly A[]): Some<A> | null {
  for (const x of xs) if (p(x)) return { some: x };
  return null;
}

/** `List.head?` on a list of nullable values. */
export function listHeadBoxed<A>(xs: readonly A[]): Some<A> | null {
  return xs.length === 0 ? null : { some: xs[0] as A };
}

/** `List.getLast?` on a list of nullable values. */
export function listLastBoxed<A>(xs: readonly A[]): Some<A> | null {
  return xs.length === 0 ? null : { some: xs[xs.length - 1] as A };
}

export function max(a: bigint, b: bigint): bigint {
  return a < b ? b : a;
}

export function min(a: bigint, b: bigint): bigint {
  return a < b ? a : b;
}

/** `List.filterMap`, for a `B` that is not nullable. */
export function filterMap<A, B>(f: (a: A) => B | null, xs: readonly A[]): readonly B[] {
  const out: B[] = [];
  for (const x of xs) {
    const y = f(x);
    if (y !== null) out.push(y);
  }
  return out;
}

/** `List.filterMap` with a boxed result (`B` nullable). */
export function filterMapBoxed<A, B>(f: (a: A) => Some<B> | null, xs: readonly A[]): readonly B[] {
  const out: B[] = [];
  for (const x of xs) {
    const y = f(x);
    if (y !== null) out.push(y.some);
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

// Updates of an array that nothing else holds (Leanto/InPlace.lean decides
// which): in place, returning the array.

export function pushOwned<A>(xs: readonly A[], x: A): readonly A[] {
  (xs as A[]).push(x);
  return xs;
}

export function appendOwned<A>(xs: readonly A[], ys: readonly A[]): readonly A[] {
  for (const y of ys) (xs as A[]).push(y);
  return xs;
}

// A list built by `::` holds its elements in reverse, in an array of its own
// (Leanto/InPlace.lean); `x :: xs` is then `pushOwned`.

export function setOwned<A>(xs: readonly A[], i: bigint, v: A): readonly A[] {
  if (i < BigInt(xs.length)) (xs as A[])[Number(i)] = v;
  return xs;
}

// `Std.HashMap` and `Std.HashSet` (a map to `undefined`). Keys compare by
// value: builtin keys are `bigint`, `string` or `boolean`, which `Map`
// compares by value already; keys that are objects (pairs, structures) go
// into a `ValueMap`. An update returns a new map and the argument still has
// its old entries, as in Lean (see `PMap`).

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

/** A modifiable copy of `m` that compares keys by value when `m` does. */
function copyMap<K, V>(m: ReadonlyMap<K, V>): Map<K, V> {
  return byValue(m) ? new ValueMap(m) : new Map(m);
}

function isObjectKey(k: unknown): boolean {
  return typeof k === "object" && k !== null;
}

/** Whether `m` compares keys by value (holds a `ValueMap`). */
function byValue<K, V>(m: ReadonlyMap<K, V>): boolean {
  return m instanceof ValueMap || (m instanceof PMap && PMap.byValue(m));
}

/** What to restore, last first, to get a version from the next one: a key,
whether it was present, and its value then. */
type Undo<K, V> = (readonly [K, boolean, V | undefined])[];

/** One version of a map (docs/design.md §3.4, "Map updates"). The newest
version of a line of updates holds the entries in a host `Map`; an update
changes that `Map` in place, hands it to the new version, and leaves the old
version a note of how to undo the change. So a map updated in a loop, through
a structure field or across calls costs what Lean's does (Lean updates in
place when nothing else holds the map). Reading an older version first gives
it its own copy, which is what every update cost before. Iterators run over a
copy, so the `Map` never changes while it is being read.

An older version reaches every later one through its notes, so a version
the host keeps would keep every update made after it. So the line is cut:
once the notes since the line's last copy outnumber twice the map's size
(and 16), the next update copies the map instead (O(n), so O(1) per update
amortized), and the version before it keeps its own entries. A kept version
then holds at most one such stretch of notes and one copy: O(n), however
many updates follow. */
class PMap<K, V> implements ReadonlyMap<K, V> {
  #data: Map<K, V> | null;
  #next: PMap<K, V> | null = null;
  #undo: Undo<K, V> = [];
  /** The notes left since this line's last copy (newest version only). */
  #run = 0;

  constructor(data: Map<K, V>) {
    this.#data = data;
    if (!inspectInstalled) installInspect();
  }

  static byValue<K, V>(m: PMap<K, V>): boolean {
    return m.#own() instanceof ValueMap;
  }

  /** This version's entries, held by it alone. */
  #own(): Map<K, V> {
    if (this.#data !== null) return this.#data;
    const undos: Undo<K, V>[] = [];
    let v: PMap<K, V> = this;
    while (v.#data === null) {
      undos.push(v.#undo);
      v = v.#next!;
    }
    const data = copyMap(v.#data);
    for (let i = undos.length - 1; i >= 0; i--) {
      const u = undos[i]!;
      for (let j = u.length - 1; j >= 0; j--) {
        const [k, had, x] = u[j]!;
        if (had) data.set(k, x as V);
        else data.delete(k);
      }
    }
    this.#data = data;
    this.#next = null;
    this.#undo = [];
    this.#run = 0;
    return data;
  }

  /** `m` changed by `f`, which gets functions that set and delete entries:
  in place when `m` is a `PMap` (which keeps a note to undo it), otherwise on
  a copy. `objectKeys`: a key about to be added may be an object. */
  static edit<K, V>(
    m: ReadonlyMap<K, V>,
    objectKeys: boolean,
    f: (set: (k: K, v: V) => void, del: (k: K) => void) => void,
  ): ReadonlyMap<K, V> {
    const old = m instanceof PMap ? m : null;
    let data = old !== null ? old.#own() : copyMap(m);
    let undo: Undo<K, V> | null = old !== null ? [] : null;
    if (objectKeys && !(data instanceof ValueMap)) {
      data = new ValueMap(data);
      undo = null;
    } else if (old !== null && old.#run > 2 * data.size + 16) {
      // cut the line: `old` keeps its entries, the update gets a copy
      data = copyMap(data);
      undo = null;
    }
    const d = data;
    const u = undo;
    if (old === null || u === null) {
      f((k, v) => d.set(k, v), (k) => d.delete(k));
      return new PMap(d);
    }
    f(
      (k, v) => {
        u.push([k, d.has(k), d.get(k)]);
        d.set(k, v);
      },
      (k) => {
        u.push([k, d.has(k), d.get(k)]);
        d.delete(k);
      },
    );
    const out = new PMap(d);
    out.#run = old.#run + u.length;
    old.#data = null;
    old.#next = out;
    old.#undo = u;
    old.#run = 0;
    return out;
  }

  get size(): number {
    return this.#own().size;
  }

  get(k: K): V | undefined {
    return this.#own().get(k);
  }

  has(k: K): boolean {
    return this.#own().has(k);
  }

  forEach(f: (v: V, k: K, m: ReadonlyMap<K, V>) => void, self?: unknown): void {
    for (const [k, v] of this) f.call(self, v, k, this);
  }

  entries(): ReturnType<Map<K, V>["entries"]> {
    return new Map(this.#own()).entries();
  }

  keys(): ReturnType<Map<K, V>["keys"]> {
    return new Map(this.#own()).keys();
  }

  values(): ReturnType<Map<K, V>["values"]> {
    return new Map(this.#own()).values();
  }

  [Symbol.iterator](): ReturnType<Map<K, V>["entries"]> {
    return this.entries();
  }
}

/** Node's `console.log` shows a map's entries. Installed on the first map
made, not as a method: bundlers keep a class with a computed method name
(`[Symbol.for(…)]`), and with it the map code, in a program with no map. */
let inspectInstalled = false;
function installInspect(): void {
  inspectInstalled = true;
  Object.defineProperty(PMap.prototype, Symbol.for("nodejs.util.inspect.custom"), {
    value: function (this: ReadonlyMap<unknown, unknown>): Map<unknown, unknown> {
      return new Map(this);
    },
    writable: true,
    configurable: true,
  });
}

/** A map from host entries; use it for maps whose keys are objects. */
export function mapOf<K, V>(entries: Iterable<readonly [K, V]>): ReadonlyMap<K, V> {
  return mapInsertMany(new Map<K, V>(), [...entries]);
}

export function mapEmpty<K, V>(): ReadonlyMap<K, V> {
  return new PMap(new Map<K, V>());
}

export function mapInsert<K, V>(m: ReadonlyMap<K, V>, k: K, v: V): ReadonlyMap<K, V> {
  return PMap.edit(m, isObjectKey(k), (set) => set(k, v));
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
  return PMap.edit(m, false, (_, del) => del(k));
}

/** `m.alter k f`, for a `V` that is not nullable. */
export function mapAlter<K, V>(m: ReadonlyMap<K, V>, k: K, f: (v: V | null) => V | null): ReadonlyMap<K, V> {
  const v = f(m.has(k) ? (m.get(k) as V) : null);
  return v === null ? mapErase(m, k) : mapInsert(m, k, v);
}

/** `m[k]?` for a nullable `V`. */
export function mapGetBoxed<K, V>(m: ReadonlyMap<K, V>, k: K): Some<V> | null {
  return m.has(k) ? { some: m.get(k) as V } : null;
}

/** `m.alter k f` for a nullable `V`. */
export function mapAlterBoxed<K, V>(
  m: ReadonlyMap<K, V>,
  k: K,
  f: (v: Some<V> | null) => Some<V> | null,
): ReadonlyMap<K, V> {
  const v = f(mapGetBoxed(m, k));
  return v === null ? mapErase(m, k) : mapInsert(m, k, v.some);
}

export function mapModify<K, V>(m: ReadonlyMap<K, V>, k: K, f: (v: V) => V): ReadonlyMap<K, V> {
  return m.has(k) ? mapInsert(m, k, f(m.get(k) as V)) : m;
}

/** `m₁ ∪ m₂`: on a key in both, the value from `m₂`. */
export function mapUnion<K, V>(a: ReadonlyMap<K, V>, b: ReadonlyMap<K, V>): ReadonlyMap<K, V> {
  if (b.size === 0) return a;
  const entries = [...b];
  return PMap.edit(a, byValue(b), (set) => {
    for (const [k, v] of entries) set(k, v);
  });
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
  const out = byValue(m) ? new ValueMap<K, V>() : new Map<K, V>();
  for (const [k, v] of m) if (f(k, v)) out.set(k, v);
  return new PMap(out);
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
  return PMap.edit(m, kvs.some(([k]) => isObjectKey(k)), (set) => {
    for (const [k, v] of kvs) set(k, v);
  });
}

export function mapOfList<K, V>(kvs: readonly (readonly [K, V])[]): ReadonlyMap<K, V> {
  return mapInsertMany(mapEmpty<K, V>(), kvs);
}

export function setOfList<K>(xs: readonly K[]): ReadonlyMap<K, undefined> {
  return setInsertMany(mapEmpty<K, undefined>(), xs);
}

/** `HashSet.ofList`/`insertMany`. */
export function setInsertMany<K>(m: ReadonlyMap<K, undefined>, xs: readonly K[]): ReadonlyMap<K, undefined> {
  if (xs.length === 0) return m;
  return PMap.edit(m, xs.some(isObjectKey), (set) => {
    for (const x of xs) set(x, undefined);
  });
}

/** `s₁ == s₂` on sets: the same elements. */
export function setEq<K>(a: ReadonlyMap<K, undefined>, b: ReadonlyMap<K, undefined>): boolean {
  if (a.size !== b.size) return false;
  for (const k of a.keys()) if (!b.has(k)) return false;
  return true;
}

// For host code and its tests. A map from generated code (`PMap`) keeps its
// entries in private fields, so host tools see an object with no properties:
// `assert.deepStrictEqual` calls any two such maps equal, `structuredClone`
// and `JSON.stringify` give `{}`, and it is not `instanceof Map`.

/** Whether `a` and `b` are equal Lean values: numbers, strings, booleans,
`null`/`undefined` by `===`, arrays element by element, maps and sets by
`mapEquals`, structures and union values field by field (their own
enumerable properties). */
export function valueEquals(a: unknown, b: unknown): boolean {
  if (a === b) return true;
  if (typeof a !== "object" || typeof b !== "object" || a === null || b === null) return false;
  if (Array.isArray(a)) {
    if (!Array.isArray(b) || a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) if (!valueEquals(a[i], b[i])) return false;
    return true;
  }
  if (Array.isArray(b)) return false;
  const am = isMap(a), bm = isMap(b);
  if (am || bm) return am && bm && mapEquals(a, b);
  const ka = Object.keys(a), kb = Object.keys(b);
  if (ka.length !== kb.length) return false;
  for (const k of ka) {
    if (!Object.hasOwn(b, k)) return false;
    if (!valueEquals((a as Record<string, unknown>)[k], (b as Record<string, unknown>)[k])) return false;
  }
  return true;
}

function isMap(x: object): x is ReadonlyMap<unknown, unknown> {
  return x instanceof Map || x instanceof PMap;
}

/** Whether two maps (or sets) have the same keys, compared as `b` compares
them (by value for maps from generated code or `rt.mapOf`), and equal values
(`eq`, by default `valueEquals`). Use it, not `assert.deepStrictEqual`, to
compare generated maps: `assert.ok(rt.mapEquals(a, b))`. */
export function mapEquals<K, V>(
  a: ReadonlyMap<K, V>,
  b: ReadonlyMap<K, V>,
  eq: (x: V, y: V) => boolean = valueEquals,
): boolean {
  if (a.size !== b.size) return false;
  for (const [k, v] of a) if (!b.has(k) || !eq(v, b.get(k) as V)) return false;
  return true;
}

/** A host `Map` with `m`'s entries, for host tools: `assert.deepStrictEqual`
compares two of them by their entries (object keys by value too), and
`structuredClone` copies them. Its own lookups compare object keys by
identity, as any `Map`'s do: look up with the keys it holds. */
export function toMap<K, V>(m: ReadonlyMap<K, V>): Map<K, V> {
  return new Map(m);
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

/** `Leanto.Nat53` and `Leanto.Int53` (Leanto/Bounded.lean): plain numbers of
 * magnitude at most 2^53 - 1, so every `number` operation below is exact or
 * lands past the bound, where Lean saturates too. */
const MAX53 = 9007199254740991;
function sat53(x: number): number { return x > MAX53 ? MAX53 : x < -MAX53 ? -MAX53 : x + 0; }
/** `Nat53.ofNat`: `n`, or the bound. */
export function n53(n: bigint): number { return n > 9007199254740991n ? MAX53 : Number(n); }
/** `Int53.ofInt`: `n`, clamped to ±the bound. */
export function i53(n: bigint): number { return n > 9007199254740991n ? MAX53 : n < -9007199254740991n ? -MAX53 : Number(n); }
export function addN53(a: number, b: number): number { return sat53(a + b); }
/** Truncated at zero, as on `Nat`. */
export function subN53(a: number, b: number): number { return a > b ? a - b : 0; }
export function mulN53(a: number, b: number): number { return sat53(a * b); }
export function divN53(a: number, b: number): number { return b === 0 ? 0 : Number(BigInt(a) / BigInt(b)); }
export function modN53(a: number, b: number): number { return b === 0 ? a : a % b; }
export function negI53(a: number): number { return 0 - a; }
export function addI53(a: number, b: number): number { return sat53(a + b); }
export function subI53(a: number, b: number): number { return sat53(a - b); }
export function mulI53(a: number, b: number): number { return sat53(a * b); }
/** Euclidean, as `Int`'s `/`. */
export function divI53(a: number, b: number): number { return sat53(Number(intDiv(BigInt(a), BigInt(b)))); }
/** Euclidean (never negative), as `Int`'s `%`. */
export function modI53(a: number, b: number): number { return Number(intMod(BigInt(a), BigInt(b))); }

/** The stacks of a recursive function turned into a loop (leanto's
 * Unrecurse pass). A stack is a local of one call that never escapes it, so it
 * is pushed and popped in place, in O(1). */
export function stackNew<T>(): readonly T[] { return []; }
export function stackPush<T>(s: readonly T[], x: T): readonly T[] { (s as T[]).push(x); return s; }
export function stackTop<T>(s: readonly T[]): T { return s[s.length - 1] as T; }
export function stackPop<T>(s: readonly T[]): readonly T[] { (s as T[]).pop(); return s; }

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

// ---------------------------------------------------------------------------
// JSON codecs (docs/design.md §3.5). `leanto gen --to ts` writes a
// `<Module>.codec.ts` next to each module with a `Codec` per type; these are
// the codecs of the builtin types they are built from.

/** A JSON value, as `JSON.parse` returns and `JSON.stringify` accepts. */
export type Json = null | boolean | number | string | readonly Json[] | { readonly [key: string]: Json };

/** Encodes values of `T` as JSON and decodes them back, validating. */
export interface Codec<T> {
  encode(v: T): Json;
  /** Throws a `DecodeError` naming the JSON path (`$.items[2].qty`) of the
  first malformed value. `path` is the path of `j` itself (default `$`). */
  decode(j: unknown, path?: string): T;
  /** Whether `encode` can give `null` (`Unit`, `Option`): an `Option` of
  such a type boxes `some` as `{"some": ...}`. */
  readonly nullable?: true;
}

/** Malformed JSON given to a decoder. */
export class DecodeError extends Error {
  /** JSON path of the malformed value, `$` being the whole document. */
  readonly path: string;
  constructor(path: string, message: string) {
    super(`${path}: ${message}`);
    this.name = "DecodeError";
    this.path = path;
  }
}

function describe(j: unknown): string {
  if (j === undefined) return "nothing";
  if (Array.isArray(j)) return "an array";
  if (j === null) return "null";
  if (typeof j === "string") return `the string ${JSON.stringify(j.length > 40 ? j.slice(0, 40) + "…" : j)}`;
  if (typeof j === "object") return "an object";
  return `the ${typeof j} ${String(j)}`;
}

function fail(path: string, expected: string, j: unknown): never {
  throw new DecodeError(path, `expected ${expected}, got ${describe(j)}`);
}

/** `path` extended by an object key. */
export function keyPath(path: string, key: string): string {
  return /^[A-Za-z_$][A-Za-z0-9_$]*$/.test(key) ? `${path}.${key}` : `${path}[${JSON.stringify(key)}]`;
}

function decodeBig(j: unknown, path: string, what: string, signed: boolean): bigint {
  if (typeof j !== "string" || !(signed ? /^(0|-?[1-9][0-9]*)$/ : /^(0|[1-9][0-9]*)$/).test(j)) {
    fail(path, `${what} as a string of decimal digits`, j);
  }
  return BigInt(j);
}

/** `Nat`: a string of decimal digits, `"0"` or without leading zeros. */
export const natCodec: Codec<bigint> = {
  encode: (v) => v.toString(),
  decode: (j, path = "$") => decodeBig(j, path, "a Nat", false),
};

/** `Nat53`: a JSON number. */
export const n53Codec: Codec<number> = {
  encode: (v) => v,
  decode: (j, path = "$") => {
    if (typeof j !== "number" || !Number.isSafeInteger(j) || j < 0) fail(path, "a Nat53 (a whole number from 0 to 2^53 - 1)", j);
    return j + 0;
  },
};

/** `Int53`: a JSON number. */
export const i53Codec: Codec<number> = {
  encode: (v) => v,
  decode: (j, path = "$") => {
    if (typeof j !== "number" || !Number.isSafeInteger(j)) fail(path, "an Int53 (a whole number of magnitude below 2^53)", j);
    return j + 0;
  },
};

/** `Int`: a string of decimal digits with an optional `-` (never `"-0"`). */
export const intCodec: Codec<bigint> = {
  encode: (v) => v.toString(),
  decode: (j, path = "$") => decodeBig(j, path, "an Int", true),
};

const uintCodecs = new Map<number, Codec<bigint>>();

/** `UInt8`…`UInt64`, `USize`: like `Nat`, below `2^bits`. */
export function uintCodec(bits: number): Codec<bigint> {
  let c = uintCodecs.get(bits);
  if (c === undefined) {
    const bound = 1n << BigInt(bits);
    const digits = (bound - 1n).toString().length;
    c = {
      encode: (v) => v.toString(),
      decode: (j, path = "$") => {
        // more digits than the bound has: out of range, without parsing
        // them (quadratic in their number) or echoing them all
        if (typeof j === "string" && j.length > digits && /^[1-9][0-9]*$/.test(j)) {
          throw new DecodeError(path, `${j.slice(0, digits)}… (${j.length} digits) is out of range for UInt${bits}`);
        }
        const n = decodeBig(j, path, `a UInt${bits}`, false);
        if (n >= bound) throw new DecodeError(path, `${n} is out of range for UInt${bits}`);
        return n;
      },
    };
    uintCodecs.set(bits, c);
  }
  return c;
}

export const boolCodec: Codec<boolean> = {
  encode: (v) => v,
  decode: (j, path = "$") => typeof j === "boolean" ? j : fail(path, "a boolean", j),
};

/** Lean strings are Unicode scalar values: a lone surrogate is rejected. */
export const stringCodec: Codec<string> = {
  encode: (v) => v,
  decode: (j, path = "$") => {
    if (typeof j !== "string") fail(path, "a string", j);
    if (/[\uD800-\uDFFF]/u.test(j)) throw new DecodeError(path, "a string with a lone surrogate is not a Lean String");
    return j;
  },
};

/** `Char`: a string of exactly one code point (not a surrogate). */
export const charCodec: Codec<string> = {
  encode: (v) => v,
  decode: (j, path = "$") => {
    if (typeof j !== "string") fail(path, "a Char (a string of one code point)", j);
    const cp = j.codePointAt(0);
    if (cp === undefined || j.length !== (cp > 0xffff ? 2 : 1) || (cp >= 0xd800 && cp <= 0xdfff)) {
      fail(path, "a Char (a string of one code point)", j);
    }
    return j;
  },
};

/** `Unit`: `null`. */
export const unitCodec: Codec<undefined> = {
  encode: () => null,
  decode: (j, path = "$") => j === null ? undefined : fail(path, "null (Unit)", j),
  nullable: true,
};

/** `List α` / `Array α`: a JSON array. */
export function listCodec<A>(a: Codec<A>): Codec<readonly A[]> {
  return {
    encode: (v) => v.map((x) => a.encode(x)),
    decode: (j, path = "$") => {
      if (!Array.isArray(j)) fail(path, "an array", j);
      return j.map((x: unknown, i) => a.decode(x, `${path}[${i}]`));
    },
  };
}

/** `Option α` for an `α` whose encoding is never `null`: `null` for `none`,
`v` for `some v`. A nullable `α` takes `boxedOptionCodec`. */
export function optionCodec<A>(a: Codec<A>): Codec<A | null> {
  if (a.nullable) throw new Error("optionCodec of a nullable codec: use boxedOptionCodec");
  return {
    encode: (v) => v === null ? null : a.encode(v),
    decode: (j, path = "$") => j === null ? null : a.decode(j, path),
    nullable: true,
  };
}

/** `Option α` for an `α` whose encoding can be `null` (`Option (Option α)`,
`Option Unit`), whose values are boxed (`Some`): `null` for `none`,
`{"some": v}` for `some v`. */
export function boxedOptionCodec<A>(a: Codec<A>): Codec<Some<A> | null> {
  return {
    encode: (v) => v === null ? null : { some: a.encode(v.some) },
    decode: (j, path = "$") => {
      if (j === null) return null;
      const o = decodeObject(j, path, `null or {"some": ...}`);
      return { some: decodeField(o, path, "some", a) };
    },
    nullable: true,
  };
}

/** `Except ε α`: `{"ok": v}` or `{"error": e}`. */
export function exceptCodec<E, A>(e: Codec<E>, a: Codec<A>): Codec<Except<E, A>> {
  return {
    encode: (v): Json => "ok" in v ? { ok: a.encode(v.ok) } : { error: e.encode(v.error) },
    decode: (j, path = "$") => {
      const o = decodeObject(j, path, `{"ok": ...} or {"error": ...}`);
      if (Object.hasOwn(o, "ok")) return { ok: a.decode(o["ok"], keyPath(path, "ok")) };
      if (Object.hasOwn(o, "error")) return { error: e.decode(o["error"], keyPath(path, "error")) };
      return fail(path, `{"ok": ...} or {"error": ...}`, j);
    },
  };
}

/** `α × β`: a 2-element array. */
export function prodCodec<A, B>(a: Codec<A>, b: Codec<B>): Codec<readonly [A, B]> {
  return {
    encode: (v) => [a.encode(v[0]), b.encode(v[1])],
    decode: (j, path = "$") => {
      if (!Array.isArray(j) || j.length !== 2) fail(path, "a pair (an array of 2 elements)", j);
      return [a.decode(j[0], `${path}[0]`), b.decode(j[1], `${path}[1]`)] as const;
    },
  };
}

/** Sort encoded entries by the JSON text of their keys, in code point
order, so that equal maps encode to the same text whatever their history. */
function sortByKey<T>(entries: T[], key: (t: T) => Json): T[] {
  const keyed = entries.map((t) => [JSON.stringify(key(t)), t] as const);
  keyed.sort((x, y) => stringLt(x[0], y[0]) ? -1 : stringLt(y[0], x[0]) ? 1 : 0);
  return keyed.map((x) => x[1]);
}

/** `Std.HashMap κ ν`: an array of `[key, value]` pairs, sorted by the JSON
text of the key (Lean's iteration order is not reproduced, §3.4). Duplicate
keys are rejected. */
export function mapCodec<K, V>(k: Codec<K>, v: Codec<V>): Codec<ReadonlyMap<K, V>> {
  return {
    encode: (m) => sortByKey([...m].map(([x, y]) => [k.encode(x), v.encode(y)] as const), (e) => e[0]),
    decode: (j, path = "$") => {
      if (!Array.isArray(j)) fail(path, "an array of [key, value] pairs", j);
      const kvs = j.map((e: unknown, i) => {
        const p = `${path}[${i}]`;
        if (!Array.isArray(e) || e.length !== 2) fail(p, "a [key, value] pair", e);
        return [k.decode(e[0], `${p}[0]`), v.decode(e[1], `${p}[1]`)] as const;
      });
      const m = mapOfList(kvs);
      if (m.size !== kvs.length) throw new DecodeError(path, "duplicate key in a map");
      return m;
    },
  };
}

/** `Std.HashSet α` (a map to `Unit`): an array of the elements, sorted by
their JSON text. Duplicates are rejected. */
export function setCodec<K>(k: Codec<K>): Codec<ReadonlyMap<K, undefined>> {
  return {
    encode: (m) => sortByKey([...m.keys()].map((x) => k.encode(x)), (e) => e),
    decode: (j, path = "$") => {
      if (!Array.isArray(j)) fail(path, "an array (a set)", j);
      const xs = j.map((e: unknown, i) => k.decode(e, `${path}[${i}]`));
      const m = setOfList(xs);
      if (m.size !== xs.length) throw new DecodeError(path, "duplicate element in a set");
      return m;
    },
  };
}

// Helpers for the generated codecs of structures and unions.

/** `j` as a JSON object (not an array, not null). */
export function decodeObject(j: unknown, path: string, expected = "an object"): { readonly [key: string]: unknown } {
  if (typeof j !== "object" || j === null || Array.isArray(j)) fail(path, expected, j);
  return j as { readonly [key: string]: unknown };
}

/** Field `key` of object `o` (at `path`), decoded; a missing field is an
error. Fields the type does not have are ignored. */
export function decodeField<T>(o: { readonly [key: string]: unknown }, path: string, key: string, c: Codec<T>): T {
  if (!Object.hasOwn(o, key)) throw new DecodeError(path, `missing field "${key}"`);
  return c.decode(o[key], keyPath(path, key));
}

/** The `"tag"` of a union value: one of `tags`. */
export function decodeTag<const T extends readonly string[]>(o: { readonly [key: string]: unknown }, path: string, type: string, tags: T): T[number] {
  // an own property only, as in `decodeField`: not one inherited
  const t = Object.hasOwn(o, "tag") ? o["tag"] : undefined;
  if (typeof t === "string" && tags.includes(t)) return t;
  return fail(keyPath(path, "tag"), `a constructor of ${type} (${tags.map((x) => JSON.stringify(x)).join(", ")})`, t);
}

/** A value of an enum-like inductive: one of the constructor names `tags`. */
export function decodeEnum<const T extends readonly string[]>(j: unknown, path: string, type: string, tags: T): T[number] {
  if (typeof j === "string" && tags.includes(j)) return j;
  return fail(path, `a constructor of ${type} (${tags.map((x) => JSON.stringify(x)).join(", ")})`, j);
}
