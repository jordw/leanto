[← README](../README.md)

# Using leanto from TypeScript

The generated code is plain TypeScript over plain values. You import it and
call it in your app's process. It needs no package: leanto writes its small
runtime, `rt.ts`, next to the code. Every `@[leanto]` function is proved to
return what the Lean returns before anything is written
([guide](guide.md#generate-leanto-gen)).

## Generate it

```sh
leanto gen MyApp.Domain --to ts --out src/gen
```

| Option | Meaning |
|---|---|
| `--ts-imports ts` (default) | files import each other and `rt` as `./rt.ts` |
| `--ts-imports js` | `./rt.js`, for `tsc` emitting ES modules |
| `--ts-imports bare` | `./rt`, for bundlers |
| `--no-codecs` | leave out the JSON encoders and decoders |
| `--proofs <Modules...>`, `--require-spec[=one\|any\|all]`, `--check`, `--explored <records...>` | put each function's contract in its doc comment; the same in every language, see [proofs.md](proofs.md) |

`--to` and `--out` can repeat to generate several languages in one run.

Files written, for `MyApp.Domain`:

```
src/gen/MyApp/Domain.ts   the module: types, functions, JSON codecs
src/gen/rt.ts             the runtime, one file with no imports
src/gen/.leanto-files     what leanto wrote, so a rerun removes stale files
```

A nested module imports the runtime as `../rt.ts` (one `../` per level).
Leanto never overwrites a file it did not write: it stops and lists them.
Do not edit generated files; change the Lean and regenerate. Leave the
directory out of your linter and formatter.

## How Lean types appear

| Lean | TypeScript |
|---|---|
| `Nat`, `Int`, `UInt64` | `bigint` |
| `UInt8`, `UInt16`, `UInt32`, `Char` (its code point) | `number` |
| `String`, `Bool` | `string`, `boolean` |
| structure | `readonly` interface; build it as an object literal |
| enum-like inductive | string union: `"basic" \| "silver" \| "gold"` |
| other inductive | union tagged by `tag`: `{ tag: "percent", bps: 5n }` |
| `Option α` | `α \| null`; `rt.Boxed<α>` (`null` or `{ val }`) when `α` can itself be `null` |
| `α × β` | `readonly [A, B]` |
| `List α` | `rt.List<A>`, a linked list: `null` or `{ head, tail }` |
| `Array α` | `readonly A[]` |
| `Leanto.Map`, `Leanto.Set` | `rt.Map<K, V>`, `rt.Set<A>`: balanced trees (`null` is empty) |

`Nat` and `Int` are `bigint` so that `3 - 5 = 0`, division by zero, wrapping
and values past 2^53 behave as in Lean. `UInt8` to `UInt32` wrap in `number`
arithmetic. A type argument becomes a type parameter (`Except<E, A>`).
Functions never modify their arguments. `Except` is an ordinary generated
union, `{ tag: "ok", a } | { tag: "error", a }`.

A list is not an array: use `rt.arrOfList(l)` and `rt.arrToList(xs)` at the
boundary. A map is a tree you read through the Lean functions that use it
(or by walking `key`, `val`, `left`, `right`); two equal maps can be
different trees.

## Calling it

Every `@[leanto]` function is exported under its Lean name, with namespaces
joined by `_` (`Date.ofDays` is `Date_ofDays`). A constant is a function of
no arguments: `catalog()`. Helper functions are not exported. The
arguments are not checked at run time: pass the types above (`tsc` checks
that for you). `panic!` and an out-of-range `xs[i]!` behave as in Lean.

```ts
import { subtotal, discounted } from "./gen/Shop.ts";
import { arrToList } from "./gen/rt.ts";

const items = arrToList([{ sku: "a", unitCents: 250n, qty: 3n }]);
subtotal(items);            // 750n
discounted(849n, 15n);      // 722n
```

Convert `number` to `bigint` where your values come in (`BigInt(n)`), and
back with `Number(b)` only when it fits. `JSON.stringify` throws on a
`bigint`; use the generated codecs instead. A real host is
[apps/billing/host/ts/billing.ts](../apps/billing/host/ts/billing.ts).

## JSON

Unless `--no-codecs`, the module also exports, for each type that its
function signatures use, `encodeT(a: T): string` and
`decodeT(text: string): Except<string, T>`, as Lean's own
`Leanto.EncodeJson` writes it. `Nat`, `Int` and `UIntN` are decimal strings
(so nothing is lost past 2^53), a `Char` is a one-character string, a
structure is an object, a union an object with `"tag"`, an `Option` is
`null` or the value, a pair is an array, and a map is an array of
`[key, value]` in key order. A decode error says where in the text it is and
why (`$.qty: expected …`). A host that stores accounts:

```ts
const row = encodeAccount(account);
const r = decodeAccount(row);
if (r.tag === "error") throw new Error(r.a);
const back = r.a;
```

A workflow also gets `…Start`, `…Next` and `…Trace`
([workflows.md](workflows.md)).

## Checks the project runs

`Small/ts/check.sh` generates the code and runs `tsc` on it under the
strictest settings in [Small/config/tsconfig.json](../Small/config/tsconfig.json)
(`strict`, `noUncheckedIndexedAccess`, `exactOptionalPropertyTypes`,
`noUnusedLocals`, `verbatimModuleSyntax`, `erasableSyntaxOnly`, and more),
then runs it against Lean's own answers for the runtime's operations and for
sample programs. [tests/host/run.sh](../tests/host/run.sh) generates a host
project's code and runs it under Node (22.18 or later runs `.ts` directly);
the billing app checks its conformance vectors against the generated
TypeScript. No linter runs on generated code.
