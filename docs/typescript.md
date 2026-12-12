[← README](../README.md)

# Using leanto from TypeScript

The generated code is TypeScript over plain values. You import it and call
it inside your app's process. Nothing is serialized, and your app depends
on neither Lean nor any package.

## Generate it and commit it

```sh
leanto gen MyApp.Domain --to ts --out src/gen           # or --ts-imports js|bare, below
```

This writes one `.ts` file per Lean module (`src/gen/MyApp/Domain.ts`),
plus `src/gen/Lean.ts` with the parts of Lean's library you use, and
`src/gen/runtime.ts`, a single file with no dependencies. With
`--runtime package`, the code imports the npm package `@leanto/runtime`
instead (see below).

Commit `src/gen`, and regenerate it in the same change as the Lean it comes
from. In CI, regenerate and run `git diff --exit-code src/gen` to catch
drift. Every file starts with `// @generated … Do not edit.` Mark the
directory `linguist-generated` in `.gitattributes`, and leave it out of
your linter and formatter (`ignores: ["src/gen/"]` in `eslint.config.js`).

Every test run checks that the generated code passes `tsc --strict`, with
`noUncheckedIndexedAccess`, `exactOptionalPropertyTypes` and the rest of
tests/ts/tsconfig.json. It also passed typescript-eslint's
`recommendedTypeChecked` with no findings when last checked by hand (on a
sample app, December 2026), but no linter runs on it in CI. Stricter or
stylistic rule sets (`strictTypeChecked`, `stylistic`, formatters) will
flag it. That is why you exclude it instead of fixing it by hand: a fix
belongs in leanto, and reaches your code when you regenerate.

## One runtime for several trees: the npm package

By default the runtime is `runtime.ts`, written into each output directory.
Two `leanto gen` roots (or two projects) then each have their own copy, and
values do not mix between them. A map built by one copy's `rt.mapOf` is not
a map to the other copy, and `e instanceof rt.DecodeError` is false for the
other copy's errors. With `--runtime package` (or `--ts-runtime package`),
the generated code imports the npm package `@leanto/runtime` instead, and
no `runtime.ts` is written:

```sh
# exactly leanto's version: the npm package @leanto/runtime (published at
# every leanto release), or the tarball attached to its GitHub release
npm install --save-exact @leanto/runtime@0.7.1
leanto gen MyApp.Billing --to ts --out src/gen/billing --runtime package
leanto gen MyApp.Rollout --to ts --out src/gen/rollout --runtime package
```

```ts
import * as rt from "@leanto/runtime";
import { decodeInvoice } from "./gen/billing/MyApp/Billing.codec.ts";
```

The package's version is always the leanto version that generated the
code, because the runtime's helpers change between versions. Pin it
exactly (`--save-exact`, no `^`). Every generated file that uses the runtime
starts with `rt.requireVersion("0.7.1");` after its imports: with another
version installed, `tsc` rejects that call, since the parameter's type is
the installed runtime's version. In code that is not type-checked, the
call throws when the module is loaded, naming both versions. When you
upgrade leanto, regenerate and bump the package in the same change.

The package is ES2022 modules with type declarations (`dist/runtime.js`,
`dist/runtime.d.ts`) and no dependencies. It needs no ambient types, so it
type-checks with `"types": []`, and it works with every `--ts-imports`
style (bundlers, `tsc` with `nodenext`, Node). [`tests/npm/`](../tests/npm/)
is a host app that installs the packed tarball, uses two separately
generated trees, type-checks under the strictest settings with
`"types": []`, and runs under Node.

It is published on npm as `@leanto/runtime` at the same version
as every leanto release (from 0.4.0 on; without a provenance attestation so
far, for reasons in docs/findings.md). Install it with
`npm install --save-exact @leanto/runtime@<version>`. The tarball attached
to the GitHub release works too:
`npm install --save-exact
https://github.com/jordw/leanto/releases/download/v<version>/leanto-runtime-<version>.tgz`
(from 0.3.0 on; [guide.md](guide.md#install-the-runtime)
has every language). You can also build the tarball with `bin/release`
(`dist/leanto-runtime-<version>.tgz`) or `bin/dev sh runtime/ts/pack.sh <dir>`
and install that file.

`--runtime file`, which writes `runtime.ts`, remains the default. The
generated code then needs nothing installed and no registry, and it cannot
get out of step with its runtime.

## Import style and tsconfig

`--ts-imports` picks how generated files import one another and the
runtime:

| `--ts-imports` | Specifiers | Use with |
|---|---|---|
| `ts` (default) | `./Domain.ts` | Vite, Bun, Deno, Node 22.18+/23.6+ running `.ts` directly, `tsx`; `tsc --noEmit` with `"allowImportingTsExtensions": true`, or `tsc` emitting with `"rewriteRelativeImportExtensions": true` (TypeScript 5.7+) |
| `bare` | `./Domain` | bundlers (Vite, webpack, esbuild, Next.js); `tsc` with `"moduleResolution": "bundler"` |
| `js` | `./Domain.js` | `tsc` emitting for Node, with `"module"`/`"moduleResolution": "nodenext"` (or `node16`). ESM with `"type": "module"` in package.json; CommonJS without it, but then not with `verbatimModuleSyntax`, which rejects every `import`/`export` (TS1295/TS1287) |

In a project with no `tsconfig.json`, `leanto init` writes one for `ts`
(`nodenext`, `rewriteRelativeImportExtensions`, `strict`, output in
`dist/`), so that plain `tsc` checks and emits the generated code. After
that, the file is yours to change.

`bin/test` checks each style. [`tests/imports/`](../tests/imports/) runs
`tsc --noEmit` with bundler resolution for `bare`, and for `js` a `tsc`
emit with `nodenext` followed by `node` on the output, as ESM and as
CommonJS. [`tests/ts/`](../tests/ts/) covers `ts`. The generated code is
ES2022 modules with `bigint` literals, so it needs `"target": "es2020"` or
later. It type-checks under the strictest settings (`strict`,
`noUncheckedIndexedAccess`, `exactOptionalPropertyTypes`,
`noUnusedLocals`/`Parameters`, `verbatimModuleSyntax`,
`erasableSyntaxOnly`), so your tsconfig needs no exceptions for it.

## Calling generated code

Every `@[leanto]` function is exported under its Lean name, with
namespaces joined by `_` (`Cluster.agrees` is `Cluster_agrees`). Its doc
comment points back to the Lean source. The `_` keeps the name greppable
back to Lean, and it can never collide with another declaration:
`State.ofRooms` and a top-level `stateOfRooms` are both legal Lean. If you
want an idiomatic name at your boundary, re-export it once:
`export { State_ofRooms as stateOfRooms } from "./logic/Logic.js"`. Values
are what you would write by hand ([design.md §3.3](design.md)):

```ts
import { subtotal, type LineItem } from "./gen/Examples/Cart.js";   // --ts-imports js
import * as rt from "./gen/runtime.js";

const items: LineItem[] = [{ sku: "a", unitCents: rt.nat(req.cents), qty: 3n }];
const total: bigint = subtotal(items);
```

The import specifiers follow `--ts-imports`
([above](#import-style-and-tsconfig)): `./gen/Examples/Cart.js` with `js`
(what `leanto init` picks for a `nodenext`/`node16` tsconfig),
`./gen/Examples/Cart.ts` with `ts`, and `./gen/Examples/Cart` with `bare`.
They are relative to the importing file, so from `src/index.ts`, code
generated into `src/logic/` is `./logic/Logic.js`.

- A constant (`@[leanto] def freeShippingCents : Nat := 5000`) is a
  function of no arguments: call it as `freeShippingCents()`. In every
  language it is computed at each call, so keep it a literal or cache the
  result (see [Constants](guide.md#constants)).
- `Float` is a `number` (IEEE-754 binary64, edge for edge,
  [design.md §3.3](design.md)). `Float.pow` follows the host's `Math.pow`,
  so it is not bit-identical to other platforms' libm. `Int8`..`Int64`/`ISize`
  are `bigint`. They wrap, `/` and `%` truncate (sign of the dividend), and
  `÷0` is 0.
- Every argument of a `@[leanto]` function is checked on entry, and so is
  what it holds, down through structures, options, pairs and union
  payloads. The checks cover:
  - its type (`bigint`, `string`, `boolean`, an object, an array);
  - `Nat` ≥ 0, and `UIntN`, `Int8`..`Int64`/`ISize` and `Fin n` in range;
  - strings, which must not contain a lone surrogate;
  - union and enum tags, which must be among the constructors.

  Without these checks, generated code could compute a result Lean cannot,
  because the proofs assume the arguments are what their types say. For
  example, `cartTotal(items, -500n)` throws
  `RangeError: leanto: discount: expected a natural number, got -500`. A
  `UInt8` field `code: 256n` of an argument `line` throws
  `leanto: line.code: 256 is out of range for UInt8`, and
  `area({ tag: "triangle" })` throws
  `TypeError: leanto: s: not a Shape: "triangle" is not one of its constructors`.

  The check costs O(1) per argument, a few nanoseconds per checked value.
  By default it does **not** check the elements of lists, arrays and maps
  or the recursive parts of recursive types, since that would walk the
  whole value on every call. With `items: readonly LineItem[]`, an item's
  `qty: -3n` goes through. `rt.setArgChecks("deep")` checks those too, at
  O(size of the arguments) per call; turn it on in tests and development.
  A `match` on a union or enum value with an unknown tag always throws
  (`rt.badTag`), whether checks are on or not. Check list elements where
  your input comes in, with `rt.nat`, `rt.uint` and `rt.str`
  ([below](#bigint-at-the-boundary)), or decode the input with the [JSON
  codecs](#json-when-values-leave-the-process), which check everything.
  Functions that are not `@[leanto]` (helpers, and what generated code
  calls internally) check nothing.
- Structures are `readonly` interfaces. Build them as object literals.
- Enum-like inductives are string unions (`"basic" | "gold"`). Other
  inductives are unions tagged by `tag` (`{ tag: "circle", r: 2n }`), and
  a Lean field named `tag` becomes `tag_`. `switch (v.tag)` narrows them.
- `Option α` is `α | null`. An `Option` of an `Option` or of `Unit` boxes
  its value, so that `some none` is not `none`: `Option (Option Nat)` is
  `rt.Some<bigint | null> | null`, and `some none` is written
  `{ some: null }`. Its JSON is `{"some": null}`, as `Leanto.EncodeJson`
  writes it.
- `Except ε α` is `{ ok: a } | { error: e }` (`rt.Except`), `α × β` is a
  `readonly [A, B]` tuple, and `List`/`Array` are `readonly A[]`.
- `TreeMap`/`TreeSet` (`Std.TreeMap`, `Std.TreeSet`) are `rt.TreeMap<K, V>`,
  a persistent map in key order (docs/design.md §3.3.1). Read it with
  `rt.treeMapToList` and friends, and build one with `rt.treeMapOf` or a
  codec. Do not pass a `Map` where one is expected.
- `HashMap`/`HashSet` are `rt.HashMap<K, V>`, a `ReadonlyMap` (a set maps
  to `undefined`). Only generated code and `rt.mapOf(entries)`,
  `rt.mapOfList` and `rt.setOfList` make one. Keys compare by value, using
  their type's declared fields, so a key object with an extra property is
  the same key, as `==` says. A host `new Map` compares objects by
  identity, so tsc rejects it where a `HashMap` is expected, and a lookup
  by an object key in one passed with a cast throws a `TypeError`.

  A map from generated code is not a `Map` (`instanceof Map` is false),
  but host tools see its entries:
  - `assert.deepStrictEqual` and `assert.deepEqual` compare two maps by
    their entries, also inside structures and arrays, through the map's
    one own property, `contents`. Order does not matter, object keys
    compare by value, and it makes no difference which updates made them.
  - `JSON.stringify` writes `[[key, value], …]` (a set: `[key, …]`), the
    codecs' shape but unsorted. It throws on a `bigint`, as it does for
    any `bigint`.
  - `structuredClone` throws a `DataCloneError`, because a map cannot be
    cloned as one.

  `rt.mapEquals(a, b)` (or `rt.valueEquals` on values that contain maps)
  compares as Lean's `==` does. `rt.toMap(m)` returns a `Map` copy for
  tools that need a `Map`, `structuredClone` among them.
- Functions never modify their arguments, except the consuming entry
  points (`…Consume`, guide.md "Driving a state machine from host code").
  They keep no state between calls, and the values they return can be
  shared freely.
- `panic!` and an out-of-range `xs[i]!` behave as in Lean: they print the
  message (`console.error`) and go on with the type's default. They do not
  throw.

## Plain numbers: `Leanto.Nat53` and `Leanto.Int53`

When a value is a timestamp, a count or a size, nowhere near 2⁵³, declare it
`Leanto.Nat53` or `Leanto.Int53` in Lean instead of `Nat`/`Int`. leanto
generates it as a plain `number` (Rust `u64`/`i64`, Java `long`, Go
`uint64`/`int64`, Python and Ruby `int`), so nothing is converted at the
boundary:

```lean
import Leanto
open Leanto

@[leanto] structure Lease where
  leaseFrom : Int53
  leaseMs : Nat53

@[leanto] def Lease.endsAt (l : Lease) : Int53 := l.leaseFrom + l.leaseMs.toInt53
```

```ts
export interface Lease {
  readonly leaseFrom: number;
  readonly leaseMs: number;
}
```

They hold any integer of magnitude up to 2⁵³ − 1 (`Number.MAX_SAFE_INTEGER`).
The arithmetic is defined in Lean (Leanto/Bounded.lean), and every host
reproduces it exactly:

- `+`, `-` and `*` **saturate** at the bound instead of growing past it;
- `Nat53` subtraction stops at zero;
- `/` and `%` are Lean's (Euclidean on `Int53`; by zero gives zero);
- `<`, `≤`, `=`, `==`, `min` and `max` are the host's own operators.

Proofs reason about `.val`, with `simp` lemmas such as `Nat53.val_add` and
`val_add_of_le` (a sum that stays in range is exact). Their JSON is a plain
number; `rt.n53Codec` and `rt.i53Codec` check the range when decoding.

## `bigint` at the boundary

`Nat`, `Int` and `UInt8`…`UInt64` are always `bigint`. That is what makes
`3 - 5 = 0`, wrapping, and values past 2⁵³ come out as in Lean. If you
find yourself converting ids, counts or timestamps at every call, declare
them `Leanto.Nat53`/`Int53` in Lean instead (above), and they become
`number`s. Otherwise, convert where your app's numbers come in and go out,
with the runtime's checked helpers:

| Helper | Does |
|---|---|
| `rt.nat(n: number \| bigint \| string): bigint` | a `Nat` from input; throws a `RangeError` on a negative, fractional, `NaN` or unsafe (> 2⁵³ − 1) `number`, or a string that is not decimal digits |
| `rt.int(n: number \| bigint \| string): bigint` | the same for `Int` (negatives allowed) |
| `rt.uint(bits: 8 \| 16 \| 32 \| 64, n: number \| bigint \| string): bigint` | a `UInt8`…`UInt64`; also throws when `n` is out of the type's range |
| `rt.str(s: string): string` | a `String`; throws a `RangeError` on a lone surrogate, which no Lean string holds |
| `rt.toNumber(b: bigint): number` | back to `number`, for indices, UI or JSON; throws a `RangeError` outside ±`Number.MAX_SAFE_INTEGER` instead of rounding |
| `rt.setArgChecks(mode: "shallow" \| "deep"): void` | how much a `@[leanto]` function checks of its arguments on entry. `"shallow"` (the default) checks everything but list, array and map elements and recursive parts, O(1) per argument; `"deep"` checks all of it, O(size) per call |

Don't pass `number`s where `bigint`s are expected; `tsc` rejects it. Don't
use `Number(b)` on results that can be large; `rt.toNumber` tells you when
they are. `JSON.stringify` throws on `bigint`, so convert before
serializing (`String(b)` keeps every digit).

Pass `UInt8`…`UInt64` values in range (`0n ≤ v < 2n ** 64n` for
`UInt64`; `rt.uint` checks this). Generated code wraps its own arithmetic
the way Lean does, and a `@[leanto]` function checks its own arguments
([Calling generated code](#calling-generated-code)). Values inside lists,
arrays and maps, though, are taken as given unless
`rt.setArgChecks("deep")` is on.

## JSON, when values leave the process

You never need to serialize values to call generated code. To store them
or send them over the wire, `leanto gen --to ts` also writes a codec file
next to each module that has types (`--no-codecs` leaves them out). The
format follows [design.md §3.5](design.md):

- `Nat`, `Int`, `UIntN` and `Int8`..`Int64` are decimal strings. `IntN`
  values are signed, in `[-2^(bits-1), 2^(bits-1)-1]`; the decoder
  range-checks them, and `"-0"` is never written.
- `Nat53` and `Int53` are numbers.
- `Float` is its IEEE-754 bits, `"0x"` + 16 lowercase hex digits, so every
  value round-trips exactly.
- Structures are objects, unions carry a `"tag"`, and maps are sorted
  `[key, value]` arrays.

```ts
import { LineItemCodec, decodeLineItem, encodeLineItem } from "./gen/Examples/Cart.codec.js";
import { PairCodec } from "./gen/Fixtures/Spike.codec.js";
import * as rt from "./gen/runtime.js";

const item = decodeLineItem(JSON.parse(body));   // throws rt.DecodeError: "$.qty: expected a Nat …"
JSON.stringify(encodeLineItem(item));            // {"sku":"a","unitCents":"250","qty":"3"}
const items = rt.listCodec(LineItemCodec);   // codecs compose: rt.optionCodec, rt.mapCodec, …
const pair = PairCodec(rt.natCodec);   // a generic type takes its parameters' codecs
```

Lean writes the same JSON, character for character, with
`deriving Leanto.EncodeJson` (`Leanto.encodeJson v`). The TS codecs are
tested against it.

### API JSON: `leanto gen --json api`

The canonical codecs above suit storage: every `UInt64` or `Nat` is a string.
A public API usually wants numbers and plain objects. `leanto gen --to ts
--json api` writes a second codec per type, `<T>ApiCodec`, beside the
canonical one (`--json api` needs `--runtime file`):

- `UInt8`, `UInt16`, `UInt32`, `Nat53` and `Int53` are JSON numbers.
- A `Std.HashMap String v` is an object keyed by its strings, keys in code
  point order. Other maps, sets, options, unions and structures are as
  canonical, with the API leaves inside.
- The decoder accepts a number when its exact value is an integer in range:
  `4`, `4.0` and `4e0` are 4; `4.5`, `-1`, `256` (for `UInt8`) and `2^53` (for
  `Nat53`) are rejected. A repeated key takes its last value.

Use canonical codecs for anything another leanto program reads back; use API
codecs for requests and responses. A value written in one encoding and read in
the other fails with a `DecodeError`, not silently. The rules are the same in
every language that has the flag.

The call stack does not limit nesting depth. Codecs recurse while they
can, which is fast. When an outermost `encode`/`decode` runs out of stack
(from a few thousand levels), it starts again on an explicit work stack,
at 2–3 µs per level (a 100,000-deep tree takes 0.3 s). To write JSON text
that deep, use `rt.stringifyJson(j)`: Node 24's `JSON.stringify` runs out of
stack at about 100,000 levels, while `JSON.parse` copes. A hand-written
codec (`rt.codec({ encode, decode })`) without `encodeSteps`/`decodeSteps`
still recurses. If it runs out of stack, decoding throws an
`rt.DecodeError` (`"$: nested too deeply"`) and encoding throws a
`RangeError` saying so, never the host's "Maximum call stack size
exceeded".
