# TypeScript backend audit (2026-12-05)

Scope: `Leanto/Backend/TS.lean`, `TSCodec.lean`, `TSImports.lean`, `runtime/ts/runtime.ts`, and the
parts of `Leanto/Lower.lean` / `Leanto/Own.lean` whose output the TS printer trusts. Audited **main**
(7ecf334) and a scratch merge of main + `rw/happy-seal` + `rw/rustic-crow` + `rw/brisk-crane`
("merged"). Every finding below reproduces on both trees unless it says otherwise.

## How to reproduce

```
audit/ts/run.sh                        # build probe/ (a host Lean project) and gen TS from main  -> probe/out
audit/ts/run.sh merged <checkout>      # same against a merged checkout (its leanto built)        -> probe/out-merged
audit/ts/check.sh                      # every repro against both outputs (node >= 23, runs .ts directly)
audit/ts/strict.sh                     # tsc strictest + isolatedDeclarations, in the dev image
```

- `probe/Probe/*.lean`: the Lean probes. Each `#eval` writes Lean's own results to
  `probe/expected/<Module>.jsonl`; no expected value is hand-written.
- `harness.ts`: decodes each case's arguments, calls the generated function, encodes the result and
  compares the JSON with Lean's. `*.test.ts`: one file per area (below).
- `results.txt`, `results-strict.txt`: the output of `check.sh` and `strict.sh` at commit time.
- `probe/out`, `probe/out-merged`: the generated code the repros ran against (committed so each
  finding's generated output can be read without rebuilding).

Coverage: 17,100+ differential cases. No defect was found in Nat/Int arithmetic (Euclidean `/` `%`,
`bmod`, `^`, shifts, `testBit`, `toNat`, `natAbs`, `Fin` wrap-around), UInt8/16/32/64 wrapping and
conversions (1,962 cases), strings and chars (14,711 cases: code points vs UTF-16, astral vs
U+E000–U+FFFF ordering, `splitOn`, `replace`, `trimAscii`, `toNat?`, `take`/`drop`, `Char.ofNat` on
surrogates), derived `BEq`/`Ord` on structures and unions, `compare` on lists, nested `Option` /
`Option Unit` / `Except`, `get!`/`head!`/`set!`/`eraseIdx!`/`panic!` (same stderr text as Lean, same
default), brisk-crane's in-place updates (38 aliasing shapes + host values passed twice: all correct),
prototype pollution through the codecs (none possible), and declaration emit with
`isolatedDeclarations` (clean; no `any` in the `.d.ts` surface).

## Status (2026-12-05; #3, #15, #18 on 2026-12-06)

Fixes on main after this report, one commit per finding (`git log --grep "TS audit #"`): the last
column of the table below says **fixed**, **partly** or **not**, and docs/archive/findings-2026-11-27_2026-12-06.md (2026-12-05,
"The TypeScript audit's fixes") what was learned. Every fix has a regression case: a six-language
fixture where the bug was in Lower or the IR, otherwise a TypeScript test.

## Ranked findings

Severity: **wrong** = wrong result, **crash** = exception where Lean returns, **type** = unsound or
non-compiling types, **perf**, **ergo** (ergonomics), **style**. Status: **confirmed** = reproduced
here; **suspected** = read in the code, not run.

| # | Severity | Finding | Status |
|---|---|---|---|
| 1 | crash, type | Partial application of a function value prints as a call with too few arguments (`List.eraseDups` crashes on every type) | confirmed; **fixed** (Lower `applyVar`, all six; Fixtures/Partial.lean) |
| 2 | wrong | Field and constructor names renamed in TS (`δ`→`d`, `x'`→`x_`, `_hidden`→`hidden`, `__proto__`→`proto__`) but not in Lean's JSON: codecs reject Lean's output | confirmed; **fixed** (IR `Field.json`/`Ctor.json`, all six codecs; Fixtures/JsonNames.lean) |
| 3 | wrong, type | Value-keyed maps break at the host boundary: a host `new Map`, or a key with an extra property (legal by structural typing, no cast), silently misses or duplicates keys | confirmed; **fixed**: `rt.HashMap` brand + `TypeError` on a host `Map` with object keys; keys compare by a hash and `==` generated per key type from its declared fields (`$key_T`, 2026-12-06), so a key with an extra property is the same key; a host `rt.mapOf` holding two keys that differ only in extra properties is a named `TypeError` (tests/ts/hostboundary.test.ts) |
| 4 | perf (DoS) | rustic-crow `strFindStr` is O(n·m) on non-ASCII strings: 2.3 s vs Lean's 1.1 ms at 80 KB | confirmed (merged); **fixed** (TS; Java's search is still O(n·m)) |
| 5 | perf (memory) | Keeping an old version of a map retains every later update (`PMap` undo chain): +36 MB per 100k updates of a 10-key map | confirmed; **fixed** (TS; Ruby/Python/Java/Go PMaps not) |
| 6 | ergo (test integrity) | Generated maps are opaque to host tools: `assert.deepStrictEqual` says any two maps are equal, `structuredClone` gives `{}`, `instanceof Map` is false | confirmed; **partly**: `rt.mapEquals`/`rt.valueEquals`/`rt.toMap`, documented; `PMap` is not a `Map` |
| 7 | wrong | `USize` is lowered as `Nat`: `USize` arithmetic never wraps | confirmed; **fixed** (`USize` = `UInt64` in all six; loop index stays `Nat`) |
| 8 | crash | A Lean declaration named `String`, `BigInt`, `Number`, `Math`, … shadows the JS global the generated code calls | confirmed; **fixed** (`String_`; Fixtures/Globals.lean) |
| 9 | crash | Codecs recurse on the JS stack: decode fails at ~4k nesting, encode at ~9k, with `RangeError`, not `DecodeError` (Lean encodes 100k) | confirmed; **fixed** (work-stack fallback, `DecodeError` on overflow, `rt.stringifyJson`; TS only) |
| 10 | perf | A state machine the host drives (`s = step(s, e)`) is quadratic: every exported call copies the arrays it updates | confirmed; **not** (documented in costs.md and limitations.md) |
| 11 | type | Identifier collisions emit non-compiling TS instead of a located error (types sanitized to one name, type parameter vs type, `{a A}`) | confirmed; **fixed** (types numbered in TS/Ruby/Python/Java, type parameters renamed in all six; Fixtures/Collide.lean) |
| 12 | type | Generic exported functions accept nullable type arguments that change their meaning (`lastOf<bigint \| null>`, `lastOf<undefined>`) | confirmed (merged; documented for `Option`) |
| 13 | perf (memory) | rustic-crow's module-level UTF-8 cache retains the last strings and their copies: ~200 MB after four 20 MB searches | confirmed (merged); **fixed** |
| 14 | type | `break;` after `while (true)` fails `allowUnreachableCode: false` | confirmed; **fixed** (tests/ts/tsconfig.json has the strictest settings) |
| 15 | ergo | No runtime guard at the boundary: `number` for `bigint` throws deep inside or returns a `number`; out-of-range `UIntN`, negative `Nat`, lone surrogates, invalid union tags flow through | confirmed (partly documented); **fixed** (2026-12-06): every `@[leanto]` function checks its arguments on entry (`$chk_T`: types, `Nat` sign, `UIntN`/`Fin` range, lone surrogates, tags, through structures, options, pairs and union payloads; O(1) per argument), `rt.setArgChecks("deep")` adds list/array/map elements; every union/enum `switch` has `default: return rt.badTag(…)`. Not by default: scalars inside lists (documented). `keep(xs)` aliasing is not addressed |
| 16 | perf | Tree-shaking keeps `PMap`, `ValueMap`, `keyOf` (and on merged, `new TextEncoder()` at import) in a bundle that uses only `natSub` | confirmed; **fixed** (cheap part: maps and UTF-8 codecs drop out of a bundle) |
| 17 | ergo | Codec edge cases: `uintCodec` parses a 1 MB digit string before its range check and echoes all of it in the error; `decodeTag` accepts an inherited `tag` | confirmed; **fixed** (length check, `hasOwn`, hoisted `rt.uint8Codec`…) |
| 18 | perf | Structure keys (`ValueMap`) cost ~4.6× bigint keys (stringified key per operation) | confirmed (constant factor); **fixed** (2026-12-06, with #3): a generated hash and `==` per key type; `ptMap` vs `natMap` (100k inserts + lookups) 1.0–1.5× (was 4.6×, 8× on this box) |
| 19 | style | Readability of generated code: `X_LegacyRangeForInLoop` helpers with `Range` objects instead of `for`, compiler temporaries (`x53`, `y2`), panic messages concatenated at runtime, redundant spread fields | confirmed; **not** |
| — | known | Tree recursion and mutual recursion overflow at 10^5 (documented in limitations.md) | confirmed, documented |

### Top 5 to fix first

1. **#1 partial application.** It crashes ordinary library code (`List.eraseDups`) and any `xs.filter (f k)`; the fix is local to `Lower.lean`.
2. **#2 JSON field names.** It breaks the cross-language wire format the README promises ("character for character").
3. **#3 map keys at the boundary.** It returns wrong answers silently, with code that type-checks without a cast.
4. **#4 string search.** rustic-crow is being merged now. It is quadratic on user-controlled text, a denial-of-service shape in a server.
5. **#5 map snapshots.** A long-running process that keeps an initial or previous map grows its memory without bound.

---

### 1. Partial application of a function value → call with too few arguments

- **Repro:** `misc.test.ts` (probe `Probe/Misc.lean`), `data.test.ts` (`eraseDup`).
  ```lean
  @[leanto] def filterBy (f : Nat → Nat → Bool) (k : Nat) (xs : List Nat) : List Nat := xs.filter (f k)
  @[leanto] def eraseDupsNat (xs : List Nat) : List Nat := xs.eraseDups
  ```
  Generated (`probe/out/ts/Probe/Misc.ts:17`, `probe/out/ts/Lean.ts:247`):
  ```ts
  return xs.filter(f(k));                 // f has two parameters
  if (a3.some(r(head))) {                 // List_eraseDupsBy_loop, from Lean's List.eraseDups
  ```
  Lean: `useFilterBy 3 [1,5,9,2] = [5,9]` and `eraseDupsNat [1,2,1,3,2] = [1,2,3]`. TS: `TypeError: boolean false is not a function`; `eraseDups` on structures gives `TypeError: Cannot read properties of undefined`. `useMapBy` (`xs.map (g 10)`) gives `bigint is not a function`. tsc reports TS2554 on each, so a host with tsc in CI cannot build. bin/test misses it because no fixture uses `eraseDups` or a partially applied function parameter.
- **Cause:** `Leanto/Lower.lean:1761`: `.fvar f args => .apply (← varOf f) (← valueArgs args)` never compares `args` with the arity of `f`'s type. `applyConst` (`Lower.lean:1231`) eta-expands constants but not local function values. Printed as is by `TS.lean:186`.
- **Fix:** in Lower, when the variable's IR type is `.fn ps r` and fewer arguments are given, emit `.lambda` over the missing parameters (as `applyConst` does at `Lower.lean:1243-1253`). When more are given, nest `.apply`. Add `eraseDups` and a partially applied parameter to Fixtures.
- **Other backends:** suspected. The IR is shared, so the same `.apply` reaches the Python, Ruby, Go, Java and Rust printers. Not run here.

### 2. Field names renamed in TS but not in Lean's JSON

- **Repro:** `fields.test.ts` (`Probe/Fields.lean`) and `misc.test.ts` (`mkWeird`, `tagSum`).
  ```lean
  @[leanto] structure Rate where
    δ : Nat
    x' : Nat
    _hidden : Nat
    deriving Leanto.EncodeJson
  ```
  Generated: `interface Rate { readonly d: bigint; readonly x_: bigint; readonly hidden: bigint }`, and the codec reads and writes `"d"`, `"x_"`, `"hidden"`. Lean `encodeJson (mk 1)` gives `{"δ":"1","x'":"2","_hidden":"3"}`. TS `RateCodec.encode` gives `{"d":"1","x_":"2","hidden":"3"}`, and `RateCodec.decode` of Lean's JSON throws `DecodeError: missing field "d"`. Same for `__proto__` (TS `proto__`) and for constructor names.
- **Cause:** `Lower.lean:960` (fields) and `Lower.lean:909` (constructors) name them with `localBase` (`Lower.lean:528`). It drops leading `_`, maps Greek letters to Latin (`greek`), and turns other characters into `_`. `Leanto/Json.lean:112` (`key`) only renames `tag`.
- **Fix:** keep the Lean name as the JSON key and map in the codec (`decodeField(o, path, "δ", …)` into property `d`). Or apply the same mapping in `Json.lean` `key`, so all six languages and Lean agree. Note that `δ` and `x$` are valid JS identifiers. A property name only needs quoting (`"x'"`), not renaming. Add a fixture with such fields to `tests/vectors/Codecs.lean`.

### 3. Value-keyed maps at the host boundary

- **Repro:** `boundary.test.ts` (`Probe/Host.lean`).
  ```ts
  lookup(new Map([[{x:1n,y:2n}, 5n]]), {x:1n,y:2n})          // null   (Lean: some 5)
  const wide = { x: 1n, y: 2n, label: "…" }                  // a Pt by structural typing, no cast
  lookup(rt.mapOf([[k, 5n]]), wide)                          // null   (Lean: some 5)
  bump(bump(new Map(), wide), k)                             // 2 keys (Lean: 1 key, count 2)
  ptEq(k, wide)                                              // true   (generated == compares fields)
  ```
- **Cause:** `runtime/ts/runtime.ts:319-331` `keyOf` hashes `Object.keys(v)`, every own property, not the type's fields. The map type is `ReadonlyMap<K, V>` (`TS.lean:143`), which a plain `Map` satisfies. `map_get` and `map_contains` (`TS.lean:478-481`) and `mapGetD`/`mapErase`/`mapModify` call `m.get`/`m.has` on whatever map they get, so a host `Map` compares objects by identity. limitations/typescript.md tell users to use `rt.mapOf`, but nothing enforces it.
- **Fix:** derive the key from the declared fields. Generate a `keyOf` per key type (TSCodec already knows the fields), or have `ValueMap` canonicalize through the key's codec. For host maps, generated code can convert any `ReadonlyMap` that is neither `PMap` nor `ValueMap` on first use when the key type is an object (`rt.mapOf(m)`; O(n) once). Or make the parameter type a branded `rt.HashMap<K, V>` that only `mapOf`/generated code produce.

### 4. `strFindStr` is quadratic on non-ASCII strings (rw/rustic-crow)

- **Repro:** `perf.test.ts`, "string search". `@[leanto] def findAt (s p : String) : Nat := (s.find p).offset.byteIdx`, with `s = "é" ++ "a"×n` and `p = "a"×(n/4) ++ "b"`: TS 147 / 581 / 2358 ms at n = 20k / 40k / 80k (exponent 2.0). Lean (`#eval`, `expected/PerfLean.jsonl`): 0.3 / 0.6 / 1.1 ms. ASCII input (via `indexOf`) is linear.
- **Cause:** merged `runtime/ts/runtime.ts:228` `strFindStr` compares the pattern at every byte offset (`outer: for … for …`). docs/costs.md says "the host's substring search", which is only true on the ASCII path.
- **Fix:** search in the UTF-16 string with `s.indexOf(pat, i16)`, which is valid because a match of well-formed UTF-16 text is a match of code points. Convert the start position from bytes to UTF-16 with the UTF-8 copy, and convert the result back by counting bytes. Or use a linear algorithm (KMP / two-way) on the bytes. Add the worst case to `bin/test --perf`.

### 5. A kept map version retains every later update

- **Repro:** `perf.test.ts`, "a map the host updates while it keeps an old version": 100k / 200k / 400k `bump` calls on a 10-key map with the first version kept. Heap +36 / +72 / +144 MB. The first read of the kept version takes 13 / 20 / 36 ms (O(updates), not the O(n) costs.md states). Lean copies the 10-key map once and then updates in place, so memory stays O(10).
- **Cause:** `runtime.ts:441-474` `PMap.edit`: every update leaves the previous version a `#next` pointer and an undo entry, so the oldest live version reaches the whole chain. `#own()` (`runtime.ts:415`) replays it.
- **Fix:** bound the chain. When an update makes the chain from a version longer than its map's size (or some k·size), materialize that version (`#own()`) and cut its link. Better, rebuild *older* versions lazily from a periodically snapshotted base. Or make old versions copy on their first *update* rather than on the newest's. Either way, the kept version costs O(n), not O(updates).

### 6. Generated maps are opaque to host tooling

- **Repro:** `hostmaps.test.ts`. Map `a` holds `{1,2}→1` and map `b` holds `{9,9}→2`. `assert.deepStrictEqual(a, b)` passes and `notDeepStrictEqual` throws. `structuredClone(a).size` is `undefined`, `a instanceof Map` is `false`, `JSON.stringify(a)` is `{}`, and `new Map(a).get({x:1n,y:2n})` is `undefined`.
- **Cause:** `PMap` (`runtime.ts:401`) keeps its entries in private fields and does not extend `Map`, so Node's deep equality sees two objects with no own properties. Host test suites comparing generated maps pass when they should fail.
- **Fix:** make `PMap extends Map` and keep the newest version's entries in the `Map` itself (old versions materialize into their own `Map` storage). Or at least export `rt.mapEquals`/`rt.toMap` and document that `deepStrictEqual` cannot compare generated maps.
- **Status (2026-12-06): fixed** for `deepStrictEqual`, `deepEqual` and `JSON.stringify`; `structuredClone` now throws. `extends Map` is unsound with versions: an old version's own `Map` storage would hold the newest entries (or cost O(n) per update to keep), so `structuredClone` would copy wrong entries. Instead every `PMap` has one own property, `contents`, a `Proxy` whose one property `entries` is a host `Map` of that version's entries, made when read: Node's deep equality compares two maps by entries (any order, object keys by value, old versions too), and `structuredClone` throws `DataCloneError` instead of returning `{}`. `toJSON` writes `[[k, v], …]` (a set `[k, …]`). About 20 ns per map version (+8% on `mapInsert`), nothing on reads. `instanceof Map` is still false. Tests: `tests/ts/maptools.test.ts`.

### 7. `USize` does not wrap

- **Repro:** `num.test.ts`, `usizeAdd`. `(1 : USize) + (2^64-1)` is `0` in Lean and `18446744073709551616n` in TS (6 of 16 cases differ). Generated: `return a + b;`.
- **Cause:** `Lower.lean:755` maps `USize` to `.nat`, and `Lower.lean:101-104` maps `USize.add`/`decLt`/… to `nat_*`. That is right for the array-loop index it was meant for, but it also applies to user code. The JSON codec has no bound for `USize` either.
- **Fix:** lower `USize` as `.uint 64`. Lean on every supported platform is 64-bit, and `#guard System.Platform.numBits = 64` can document the assumption. Map `Array.usize`/`uget` indices to `Nat` explicitly.

### 8. Declarations named like JS globals shadow them

- **Repro:** `misc.test.ts`, `useGlobals`. `@[leanto] def String (n : Nat) : Nat := n * 5` (also `BigInt`, `Number`) becomes `export function String(n)` in the same module, and the generated `String(y)` / `BigInt(xs.length)` then call it. Lean returns `"439"`. TS throws `TypeError: Cannot mix BigInt and other types`.
- **Cause:** `TS.lean:86` checks `IR.reserved` (`IR.lean:170`), which lists keywords but not the globals the printer emits: `BigInt`, `Number`, `String`, `Math`, `Array`, `Object`, `JSON`, `Symbol`, `Map`, `globalThis`.
- **Fix:** add the globals the printer and codecs use to the reserved list. Or print them as `globalThis.BigInt`, which is uglier.

### 9. Codec depth: `RangeError` instead of `DecodeError`

- **Repro:** `deep.test.ts`. For `inductive Chain | nil | link (n : Nat) (rest : Chain)`, `ChainCodec.decode` fails at 4,096 levels and `.encode` at 9,216, with `RangeError: Maximum call stack size exceeded` (not a `DecodeError`). Lean's `encodeJson` wrote a 100,000-deep chain, `JSON.parse` takes over 10^6 levels, and the generated `sumChain`/`==` handle 10^5. `codec.test.ts` shows the same for `rt.listCodec` nested.
- **Cause:** decoders call one another (`TSCodec.lean:102-126`, `runtime.ts` `listCodec`/`decodeField`).
- **Fix:** at least catch `RangeError` in the exported `decodeX`/`encodeX` and rethrow it as a `DecodeError` with the path (`"$: nested too deeply"`), so the documented contract holds for hostile input. Ideally use an explicit work stack for recursive types, as Unrecurse does for functions.

### 10. A state machine the host drives is quadratic

- **Repro:** `perf.test.ts`. A host loop `s = step(s, e)` over `@[leanto] def step (s : St) (e : Nat) : St := { s with log := s.log.push e, … }` takes 15 / 37 / 452 / 2339 ms at 4k / 8k / 16k / 32k events (exponent 2.4). The same loop inside Lean (`steps`) takes under 1 ms. The exported `step` is `{ log: [...s.log, e], … }`, and the owned variant `step_owned` is not exported.
- **Cause:** by design (`Own.lean` §"The boundary with host code"): an exported function never assumes it owns its arguments. But this is the usual way an app uses a state machine (one event per request or message), and the limitations page lists it only indirectly.
- **Fix:** export the owned variant under a documented name (`step_consume(s, e)`: "s must not be used afterwards"), or accept an option object. Also state this cost in docs/costs.md "Patterns" ("an exported function called in a host loop: O(n) per call").
- **Status (2026-12-06): fixed.** Each exported function that would update an argument's arrays in place if it owned them has a consuming entry point `stepConsume` (Own.lean `hostConsume`: the variant with every argument array owned; a `return` that holds an array it does not own, such as a constant's, copies it, so results chain). 4k/8k/16k/32k events: 0.22 / 0.40 / 0.79 / 1.49 ms (was 17 / 46 / 584 / 2,875 ms through `step`). `LEANTO_DEV=1` records consumed arguments in a `WeakSet` and throws `rt.ConsumedError` on reuse. `perf.hostStep` (`bin/test --perf`), `tests/ts/consume.test.ts`, `tests/ts/consume-dev.test.ts`; docs/guide.md "Driving a state machine from host code".

### 11. Identifier collisions emit non-compiling TS

- **Repro:** `Probe/Collide.lean`; `results-strict.txt` lists the errors, and the codec module fails to load (`SyntaxError: Identifier 'P_Codec' has already been declared`).
  - `structure P₁` and `structure P₂` both become `P_`. The two interfaces merge into one with both fields, and there are two `P_Codec`.
  - A type parameter `t` becomes `T` and shadows a module type `T` (`interface Box<T> { other: T }`).
  - `{a A : Type}` becomes `twoParams<A, A>`.
  - `f₁`/`f₂` are numbered correctly (`f_`, `f_2`): functions are deduplicated, types are not.
- **Cause:** `TS.lean:720-723` (`generate`) builds type identifiers with `declIdent` but without `IR.declIdents`. `typeVar` (`TS.lean:88`) capitalizes without checking for collisions. `sanitize` (`TS.lean:49`) drops every non-ASCII character.
- **Fix:** run types through `declIdents` with functions; rename type variables that collide with each other or with module types (`T`, `T2`); keep Unicode letters valid in JS identifiers (`P₁` is not one, but `δ` is). Otherwise, report a located error as the Ruby/Python field-name check already does.

### 12. Generic functions accept nullable type arguments

- **Repro:** `gen.test.ts` (merged). `lastOf<bigint | null>([null])` returns `null` where Lean gives `some none`. `lastOf<undefined>([undefined])` (Unit) returns `null` where Lean gives `some ()`. tsc accepts both. The `Option` case is documented in the merged limitations.md; the `Unit` case is not.
- **Fix:** print the type parameters of exported generic declarations as `<A extends {}>` (`TS.lean:657` `typeParams`), so tsc rejects `null` and `undefined` arguments. Internal copies at Option are unaffected.

### 13. rustic-crow's UTF-8 cache retains strings

- **Repro:** `utf8cache.test.ts`. After four `find`s on 20 MB strings, with nothing held by the caller, heap is +60 MB and external memory +137–154 MB. The cache also does `new TextEncoder()` at module load (merged `runtime.ts:112-118`).
- **Fix:** key the cache on a `WeakRef` to the string, or clear it at the end of each exported call. Alternatively, skip caching above a size bound. Create the encoder lazily.

### 14. Unreachable `break;` after `while (true)`

- **Repro:** `results-strict.txt`, `Probe/Deep.ts:165` (TS7027 under `allowUnreachableCode: false`): a `case` whose body is an Unrecurse loop ends in `break;`.
- **Fix:** `TS.lean:637` `terminates`: count `.loop` as terminating (generated loops leave only through `return`/`continue`).

### 15. No runtime guard at the host boundary

- **Repro:** `boundary.test.ts`.
  - `isZero(0)` returns `false`, `ptEq({x:1,y:2},{x:1n,y:2n})` returns `false`, and `dec(5)`/`total([1,2])` throw `TypeError: Cannot mix BigInt…`.
  - `area({tag:'triangle'})` returns `undefined` typed as `bigint`.
  - `u8inc(300n)` returns `45n`.
  - `len('😀'.slice(0,1))` returns `1n`: a lone surrogate, which `rt.stringCodec` would reject, flows through generated code.
  - `keep(xs)` returns the host's own array, so later host mutation changes the result's invariants (`(xs, xs.length)`).
- Most of this is documented as "do not". It only bites with `any` or JSON without codecs, but that is how JS apps feed data in.
- **Fix:** export `rt.str(s)` (validating a Lean string) and `rt.uint(bits, n)`. Consider a dev-mode `rt.checkArgs` that generated exported functions call behind a flag. Add a `default: return rt.unreachable()` to union switches (`TS.lean:626`) so an invalid tag throws instead of returning `undefined`.

### 16–19 (lower priority)

- **16 Tree-shaking** (`bundle.sh`: esbuild 0.24.2 `--bundle --tree-shaking`). An entry importing only `dec` keeps `keyOf`, `ValueMap` (`class extends Map`) and `PMap` (computed `[Symbol.for(...)]` method); merged also keeps the top-level `TextEncoder`/`TextDecoder` construction. Fix: build the classes lazily (a `mapEmpty` that creates `PMap` on first use, or a separate `maps.ts` module imported only by code that uses maps), drop the computed `[Symbol.for(...)]` method key (bundlers treat it as a side effect), and construct the UTF-8 encoder/decoder on first use.
- **17 Codec edges** (`codec.test.ts`).
  - `uintCodec(8)` parses a 10^6-digit string (350 ms) before the range check, and its message includes all 10^6 digits. Check `j.length` against the bound's digit count first and truncate the message.
  - `decodeTag` reads `o["tag"]` without `hasOwn`, unlike `decodeField`.
  - Generated codecs call `rt.uintCodec(8)` per encode; hoist it.
- **18 `ValueMap` cost** (`perf.test.ts`). 100k inserts + lookups take 669 ms with `{x, y}` keys against 145 ms with bigint keys: `keyOf` sorts `Object.keys` and `JSON.stringify`s strings per operation. A per-type key function (#3) fixes both.
- **19 Readability** (e.g. `apps/billing/gen/ts/Billing/Account.ts`, `probe/out/ts/Probe/Perf.ts`).
  - `for i in [0:k]` becomes a helper `steps_LegacyRangeForInLoop({ start: 0n, stop: k, step: 1n }, s, 0n)` instead of a `for` loop.
  - Compiler temporaries survive (`const x5: Status = "canceled"; … x4 === x5`, `x53`, `y2`).
  - Structure updates restate unchanged fields (`{ ...s, plan: x20, status: x5, cancelAtPeriodEnd: x14 }` where `plan`/`cancelAtPeriodEnd` are `s`'s own).
  - `panic!` messages are concatenated at runtime from constants (`"PANIC at " + "Probe.Data.panicky" + " " + … + String(80n)`).
  - `instInhabitedX()` allocates a fresh object per `get!`.

## Not defects (checked)

- `Int` `/` `%` (Euclidean, by zero), `bmod`, `^`, `Fin` `+ - *`, `UInt8/16/32/64` add/sub/mul/div/mod/shift-by-≥-width/not/xor/conversions, `toString` of negatives: all agree.
- Strings: 14,711 cases incl. astral, U+E000–U+FFFF ordering, NUL, combining marks, NBSP and `\v` `\f` in `trimAscii`, Arabic digits in `toNat?`: all agree.
- brisk-crane (`Own.lean`): `toList` aliasing, folds and loops that swap in a live array, one array in two fields, arrays in maps/unions/options/pairs/closures/arrays of arrays, owned variants across calls, host values passed twice, host callbacks returning held arrays: all agree with Lean, and host values are never changed.
- Codecs: no prototype pollution (`__proto__` keys in JSON, `Object.create` inputs), duplicate map/set keys rejected, `-0`/leading zeros/`+` rejected.
- Panics print Lean's message to stderr and return Lean's `default`.
- `isolatedDeclarations` declaration emit works; the `.d.ts` has `readonly` everywhere and no `any`. It is not precise: `Nat`, `Int`, `UInt8…64` are all `bigint`, and `Char` is `string`. Branded aliases would let tsc catch #15.
- Strictest tsc (`noPropertyAccessFromIndexSignature`, `exactOptionalPropertyTypes`, `noUncheckedIndexedAccess`, `verbatimModuleSyntax`, `isolatedModules`, `erasableSyntaxOnly`, `noUncheckedSideEffectImports`, `noImplicitOverride`, `noImplicitReturns`) passes except #1, #11 and #14.
- No circular imports: `Lean.ts` imports only `runtime.ts`; specializations are named into the using module.
