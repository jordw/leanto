[← README](../README.md)

# Using leanto from TypeScript

The generated code is ordinary TypeScript over plain values: you import it
and call it inside your app's process. Nothing is serialized, and the app
has no dependency on Lean or on any package.

## Generate it and commit it

```sh
leanto gen MyApp.Domain --to ts --out src/gen           # or --ts-imports js|bare, below
```

This writes one `.ts` file per Lean module (`src/gen/MyApp/Domain.ts`, plus
`src/gen/Lean.ts` with the parts of Lean's library you use) and
`src/gen/runtime.ts`, a single file with no dependencies (or, with
`--runtime package`, imports the npm package `@leanto/runtime` instead:
below). Commit `src/gen`
and regenerate it in the same change as the Lean it comes from (in CI,
regenerate and `git diff --exit-code src/gen` to catch drift). Mark it
`linguist-generated` in `.gitattributes` and leave it out of your linter and
formatter (`ignores: ["src/gen/"]` in `eslint.config.js`): every file starts
with `// @generated … Do not edit.` Generated code passes `tsc --strict`
(with `noUncheckedIndexedAccess`, `exactOptionalPropertyTypes` and the rest
of tests/ts/tsconfig.json) on every test run. It also passed
typescript-eslint's `recommendedTypeChecked` with no findings when last
checked by hand (on a sample app, December 2026), but no linter runs on it
in CI, and stricter or stylistic rule sets (`strictTypeChecked`,
`stylistic`, formatters) will flag it: that is why it is excluded, not
fixed by hand (a fix belongs in leanto, and is regenerated).

## One runtime for several trees: the npm package

By default the runtime is `runtime.ts`, written into each output directory.
Two `leanto gen` roots (or two projects) then each have a copy, and values
do not mix between them: a map built by one copy's `rt.mapOf` is not the
other's, and `e instanceof rt.DecodeError` is false for the other copy's
errors. With `--runtime package` (or `--ts-runtime package`) the generated code imports the npm
package `@leanto/runtime` instead, and no `runtime.ts` is written:

```sh
# exactly leanto's version: the npm package @leanto/runtime (published at
# every leanto release), or the tarball attached to its GitHub release
npm install --save-exact @leanto/runtime@0.5.0
leanto gen MyApp.Billing --to ts --out src/gen/billing --runtime package
leanto gen MyApp.Rollout --to ts --out src/gen/rollout --runtime package
```

```ts
import * as rt from "@leanto/runtime";
import { decodeInvoice } from "./gen/billing/MyApp/Billing.codec.ts";
```

The package's version is always the leanto version that generated the
code (the runtime's helpers change between versions), so pin it exactly
(`--save-exact`, no `^`). Every generated file that uses the runtime
starts with `rt.requireVersion("0.5.0");` after its imports: with another
version installed, `tsc` rejects that call (the parameter's type is the
installed runtime's version) and, in code that is not type-checked, it
throws when the module is loaded, naming both versions. Upgrading leanto
means regenerating and bumping the package in the same change.

The package is ES2022 modules with type declarations (`dist/runtime.js`,
`dist/runtime.d.ts`) and no dependencies, and it needs no ambient types: it
type-checks with `"types": []`. It works with every `--ts-imports` style
(bundlers, `tsc` with `nodenext`, Node). [`tests/npm/`](../tests/npm/) is a
host app that installs the packed tarball, uses two separately generated
trees, type-checks under the strictest settings with `"types": []` and runs
under Node. It is published on npm as `@leanto/runtime` at the same version
as every leanto release (from 0.4.0 on; without a provenance attestation so
far: see docs/findings.md, 2026-12-09), so install it as
`npm install --save-exact @leanto/runtime@<version>`; the tarball attached
to the GitHub release works too,
`npm install --save-exact
https://github.com/jordw/leanto/releases/download/v<version>/leanto-runtime-<version>.tgz`
(from 0.3.0 on; [guide.md](guide.md#install-the-runtime)
has every language), or build it with `bin/release`
(`dist/leanto-runtime-<version>.tgz`) or `bin/dev sh runtime/ts/pack.sh <dir>`
and install that file.

`--runtime file` (writing `runtime.ts`) stays the default: the generated
code then needs nothing installed and no registry, and cannot get out of
step with its runtime.

## Import style and tsconfig

`--ts-imports` picks how generated files import one another (and the
runtime):

| `--ts-imports` | Specifiers | Use with |
|---|---|---|
| `ts` (default) | `./Domain.ts` | Vite, Bun, Deno, Node 22.18+/23.6+ running `.ts` directly, `tsx`; `tsc --noEmit` with `"allowImportingTsExtensions": true`, or `tsc` emitting with `"rewriteRelativeImportExtensions": true` (TypeScript 5.7+) |
| `bare` | `./Domain` | bundlers (Vite, webpack, esbuild, Next.js); `tsc` with `"moduleResolution": "bundler"` |
| `js` | `./Domain.js` | `tsc` emitting for Node: `"module"`/`"moduleResolution": "nodenext"` (or `node16`); ESM with `"type": "module"` in package.json, CommonJS without it (not with `verbatimModuleSyntax`, which then rejects every `import`/`export`, TS1295/TS1287) |

`leanto init` in a project with no `tsconfig.json` writes one for `ts`
(`nodenext`, `rewriteRelativeImportExtensions`, `strict`, output in
`dist/`), so that plain `tsc` checks and emits the generated code;
afterwards it is yours to change.

Each is checked by `bin/test` ([`tests/imports/`](../tests/imports/): `tsc
--noEmit` with bundler resolution for `bare`; `tsc` emit with `nodenext`,
then `node` on the output, for `js`, as ESM and as CommonJS; [`tests/ts/`](../tests/ts/) for `ts`). The
generated code is ES2022 modules with `bigint` literals, so it needs
`"target": "es2020"` or later. It type-checks under the strictest settings
(`strict`, `noUncheckedIndexedAccess`, `exactOptionalPropertyTypes`,
`noUnusedLocals`/`Parameters`, `verbatimModuleSyntax`,
`erasableSyntaxOnly`), so your tsconfig needs no exceptions for it.

## Calling generated code

Every `@[leanto]` function is an exported function with the Lean name
(namespaces joined by `_`: `Cluster.agrees` is `Cluster_agrees`), and its
doc comment points back to the Lean source. The `_` keeps the name
greppable back to Lean and can never collide with another declaration
(`State.ofRooms` and a top-level `stateOfRooms` are both legal Lean); if
you want an idiomatic name at your boundary, re-export it once:
`export { State_ofRooms as stateOfRooms } from "./logic/Logic.js"`. Values are what you would
write by hand ([design.md §3.3](design.md)):

```ts
import { subtotal, type LineItem } from "./gen/Examples/Cart.js";   // --ts-imports js
import * as rt from "./gen/runtime.js";

const items: LineItem[] = [{ sku: "a", unitCents: rt.nat(req.cents), qty: 3n }];
const total: bigint = subtotal(items);
```

The specifiers follow `--ts-imports` ([above](#import-style-and-tsconfig)):
`./gen/Examples/Cart.js` with `js` (what `leanto init` picks for a
`nodenext`/`node16` tsconfig), `./gen/Examples/Cart.ts` with `ts`,
`./gen/Examples/Cart` with `bare`. They are relative to the importing file:
from `src/index.ts`, code generated into `src/logic/` is `./logic/Logic.js`.

- a constant (`@[leanto] def freeShippingCents : Nat := 5000`) is a function
  of no arguments: call it, `freeShippingCents()` (in every language it is
  computed at each call; keep it a literal or cache the result, see
  [Constants](guide.md#constants));
- `Float` is a `number` (IEEE-754 binary64, edge for edge, [design.md §3.3](design.md);
  `Float.pow` follows the host's `Math.pow`, so it is not bit-identical to
  other platforms' libm) and `Int8`..`Int64`/`ISize` are `bigint`
  (wrapping; `/` `%` truncate, sign of the dividend, `÷0` is 0).
- every argument of a `@[leanto]` function is checked on entry, and so is
  what it holds, down through structures, options, pairs and union
  payloads: its type (`bigint`, `string`, `boolean`, an object, an array),
  `Nat` ≥ 0, `UIntN`, `Int8`..`Int64`/`ISize` and `Fin n` in range, strings without a lone
  surrogate, union and enum tags among the constructors. `cartTotal(items,
  -500n)` throws `RangeError: leanto: discount: expected a natural number,
  got -500`, a `UInt8` field `code: 256n` of an argument `line` throws
  `leanto: line.code: 256 is out of range for UInt8`, `area({ tag:
  "triangle" })` throws `TypeError: leanto: s: not a Shape: "triangle" is
  not one of its constructors`, where generated code would otherwise
  compute a result Lean cannot (the proofs assume the arguments are what
  their types say). This costs O(1) per argument, a few nanoseconds per
  checked value: the elements of lists, arrays and maps and the recursive
  parts of recursive types are **not** checked by default (`items:
  readonly LineItem[]`, so an item's `qty: -3n` goes through), since that
  would be a walk over the value on every call. `rt.setArgChecks("deep")`
  checks them too, O(size of the arguments) per call: turn it on in tests
  and development. A `match` on a union or enum value with an unknown tag
  always throws (`rt.badTag`), checked or not. Check list elements where
  your input comes in, with `rt.nat`, `rt.uint` and `rt.str`
  ([below](#bigint-at-the-boundary)), or decode it with the [JSON
  codecs](#json-when-values-leave-the-process), which check everything.
  Functions that are not `@[leanto]` (helpers, and what generated code
  calls internally) check nothing;

- structures are `readonly` interfaces: build them as object literals;
- enum-like inductives are string unions (`"basic" | "gold"`), other
  inductives are unions tagged by `tag` (`{ tag: "circle", r: 2n }`;
  a Lean field named `tag` is `tag_`): `switch (v.tag)` narrows them;
- `Option α` is `α | null`, except that an `Option` of an `Option` or of
  `Unit` boxes its value, so that `some none` is not `none`: `Option (Option
  Nat)` is `rt.Some<bigint | null> | null`, with `some none` written
  `{ some: null }` (its JSON is `{"some": null}`, as `Leanto.EncodeJson`
  writes it); `Except ε α` is `{ ok: a } | { error: e }`
  (`rt.Except`); `α × β` is a `readonly [A, B]` tuple; `List`/`Array` are
  `readonly A[]`;
- `TreeMap`/`TreeSet` (`Std.TreeMap`, `Std.TreeSet`) are `rt.TreeMap<K, V>`: a persistent map in key order (docs/design.md §3.3.1); read it with `rt.treeMapToList` and friends, build one with `rt.treeMapOf` or a codec, and do not pass a `Map` where one is expected.
- `HashMap`/`HashSet` are `rt.HashMap<K, V>`: a `ReadonlyMap` (a set maps
  to `undefined`) that only generated code and `rt.mapOf(entries)`,
  `rt.mapOfList` and `rt.setOfList` make. Keys compare by value; a host
  `new Map` compares objects by identity, so tsc rejects it where a
  `HashMap` is expected, and a lookup by an object key in one passed with a
  cast throws a `TypeError`. Keys compare by their type's declared
  fields: a key object with an extra property is the same key, as `==`
  says.
  A map from generated code is not a `Map` (`instanceof Map` is false),
  but host tools see its entries: `assert.deepStrictEqual` and
  `assert.deepEqual` compare two maps by their entries (in any order,
  object keys by value, whatever updates made them), also inside
  structures and arrays, through the map's one own property, `contents`;
  `JSON.stringify` writes `[[key, value], …]` (a set: `[key, …]`), the
  codecs' shape, unsorted, and throws on a `bigint` as it does for any
  `bigint`; `structuredClone` throws a `DataCloneError` (a map cannot be
  cloned as one). `rt.mapEquals(a, b)` (or `rt.valueEquals` on values that
  contain maps) compares as Lean's `==` does, and `rt.toMap(m)` is a `Map`
  copy for tools that need a `Map`, `structuredClone` among them;
- functions never modify their arguments (except the consuming entry
  points, `…Consume`, guide.md "Driving a state machine from host code")
  and keep no state between calls; values they return can be shared
  freely;
- `panic!` and out-of-range `xs[i]!` behave as in Lean: print the message
  (`console.error`) and go on with the type's default, they do not throw.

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
Arithmetic is defined in Lean (Leanto/Bounded.lean) and reproduced exactly
by every host: `+`, `-` and `*` **saturate** at the bound instead of growing
past it, `Nat53` subtraction stops at zero, `/` and `%` are Lean's (Euclidean
on `Int53`; by zero gives zero). `<`, `≤`, `=`, `==`, `min` and `max` are the
host's own operators. Proofs reason about `.val`, with `simp` lemmas such as
`Nat53.val_add` and `val_add_of_le` (a sum that stays in range is exact).
Their JSON is a plain number; `rt.n53Codec` and `rt.i53Codec` check the
range when decoding.

## `bigint` at the boundary

`Nat`, `Int` and `UInt8`…`UInt64` are `bigint`, always: that is what makes
`3 - 5 = 0`, wrapping and values past 2⁵³ come out as in Lean. If you find
yourself converting ids, counts or timestamps at every call, declare them
`Leanto.Nat53`/`Int53` in Lean instead (above): they are `number`s. Otherwise
convert where your app's numbers come in and go out, with the runtime's
checked helpers:

| Helper | Does |
|---|---|
| `rt.nat(n: number \| bigint \| string): bigint` | a `Nat` from input; throws a `RangeError` on a negative, fractional, `NaN` or unsafe (> 2⁵³ − 1) `number`, or a string that is not decimal digits |
| `rt.int(n: number \| bigint \| string): bigint` | the same for `Int` (negatives allowed) |
| `rt.uint(bits: 8 \| 16 \| 32 \| 64, n: number \| bigint \| string): bigint` | a `UInt8`…`UInt64`; also throws when `n` is out of the type's range |
| `rt.str(s: string): string` | a `String`; throws a `RangeError` on a lone surrogate, which no Lean string holds |
| `rt.toNumber(b: bigint): number` | back to `number`, for indices, UI or JSON; throws a `RangeError` outside ±`Number.MAX_SAFE_INTEGER` instead of rounding |
| `rt.setArgChecks(mode: "shallow" \| "deep"): void` | how much a `@[leanto]` function checks of its arguments on entry: `"shallow"` (the default) everything but list, array and map elements and recursive parts, O(1) per argument; `"deep"` all of it, O(size) per call |

Do not pass `number`s where `bigint`s are expected (`tsc` rejects it), and
do not use `Number(b)` on results that can be large: `rt.toNumber` says when
they are. `JSON.stringify` throws on `bigint`, so convert before
serializing (`String(b)` keeps every digit). Pass `UInt8`…`UInt64`
values in range (`0n ≤ v < 2n ** 64n` for `UInt64`; `rt.uint` checks):
generated code wraps its own arithmetic the way Lean does, and a
`@[leanto]` function checks its own arguments ([Calling generated
code](#calling-generated-code)), but values inside lists, arrays and maps
are taken as given unless `rt.setArgChecks("deep")` is on.

## JSON, when values leave the process

Values never need to be serialized to call generated code. To store them or
send them over the wire, `leanto gen --to ts` also writes a codec file next
to each module with types (`--no-codecs` leaves them out), following
[design.md §3.5](design.md): `Nat`/`Int`/`UIntN`/`Int8`..`Int64` as decimal
strings (`IntN` signed, in `[-2^(bits-1), 2^(bits-1)-1]`, the decoder
range-checks and `"-0"` is never written; `Nat53`/`Int53` as numbers),
`Float` as its IEEE-754 bits `"0x"` + 16 lowercase hex digits (every
value round-trips exactly),
structures as objects, unions with a `"tag"`, maps as sorted `[key, value]`
arrays.

```ts
import { LineItemCodec, decodeLineItem, encodeLineItem } from "./gen/Examples/Cart.codec.js";
import { PairCodec } from "./gen/Fixtures/Spike.codec.js";
import * as rt from "./gen/runtime.js";

const item = decodeLineItem(JSON.parse(body));   // throws rt.DecodeError: "$.qty: expected a Nat …"
JSON.stringify(encodeLineItem(item));            // {"sku":"a","unitCents":"250","qty":"3"}
const items = rt.listCodec(LineItemCodec);   // codecs compose: rt.optionCodec, rt.mapCodec, …
const pair = PairCodec(rt.natCodec);   // a generic type takes its parameters' codecs
```

The same JSON comes out of Lean with `deriving Leanto.EncodeJson`
(`Leanto.encodeJson v`), character for character: that is what the TS
codecs are tested against.

Depth is not limited by the call stack. Codecs recurse while they can,
which is fast. An outermost `encode`/`decode` that runs out of stack (from
a few thousand levels) starts again on an explicit work stack, 2–3 µs
per level (a 100,000-deep tree takes 0.3 s). For text that deep, write
the JSON with `rt.stringifyJson(j)`: Node 24's `JSON.stringify` runs out of
stack at about 100,000 levels, while `JSON.parse` copes. A hand-written
codec (`rt.codec({ encode, decode })`) without `encodeSteps`/`decodeSteps`
still recurses. If it runs out of stack, decoding throws an
`rt.DecodeError` (`"$: nested too deeply"`) and encoding a `RangeError`
saying so, never the host's "Maximum call stack size exceeded".
