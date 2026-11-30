# leanto

**Write your logic in Lean. Prove what matters. Ship it as TypeScript, Ruby, Python, Java, Go or Rust.**

leanto is a code generator for [Lean 4](https://lean-lang.org). You write an
application's domain logic in Lean (pricing rules, a state machine, a
consensus protocol), state and prove the properties you care about, and
leanto generates readable code in your app's language that behaves exactly
like the Lean. Your app stays a thin shell around the generated code and has
no runtime dependency on Lean.

It is built for repositories where an AI agent writes most of the Lean and
the proofs, and humans review the specifications.

> **Status: early, and moving fast.** It works on real programs (see
> [How do we know it's correct?](#how-do-we-know-its-correct)), but there are
> no packaged releases yet (use it as a Lake dependency: [Using leanto in your project](#using-leanto-in-your-project)), the supported subset of Lean has gaps, and the
> generator's internals depend on a pinned Lean version (v4.36.0).

## What it looks like

```lean
import Leanto

@[leanto] structure LineItem where
  sku       : String
  unitCents : Nat
  qty       : Nat

@[leanto] def subtotal (items : List LineItem) : Nat :=
  items.foldl (fun acc i => acc + i.unitCents * i.qty) 0
```

```sh
leanto gen Examples.Cart --to ts --out gen/
```

<table>
<tr><th>TypeScript</th><th>Ruby</th></tr>
<tr><td>

```ts
export interface LineItem {
  readonly sku: string;
  readonly unitCents: bigint;
  readonly qty: bigint;
}

export function subtotal(items: readonly LineItem[]): bigint {
  return items.reduce((acc: bigint, i: LineItem): bigint =>
    acc + i.unitCents * i.qty, 0n);
}
```

</td><td>

```ruby
LineItem = ::Data.define(:sku, :unit_cents, :qty)

def subtotal(items)
  items.reduce(0) { |acc, i| acc + i.unit_cents * i.qty }
end
```

</td></tr>
<tr><th>Python</th><th>Rust</th></tr>
<tr><td>

```python
@dataclass(frozen=True, slots=True)
class LineItem:
    sku: str
    unit_cents: int
    qty: int

def subtotal(items: tuple[LineItem, ...]) -> int:
    return functools.reduce(
        lambda acc, i: acc + i.unit_cents * i.qty, items, 0)
```

</td><td>

```rust
pub fn subtotal(items: List<LineItem>) -> Nat {
    items.fold(Nat::from(0), |acc, i| acc + i.unit_cents * i.qty)
}
```

</td></tr>
</table>

Go and Java output is in the same spirit (`rt.Foldl(items, rt.NatOf(0), …)`,
`Rt.foldl(items, BigInteger.ZERO, …)`). The generated code works on your
language's ordinary values (interfaces, `Data` objects, dataclasses, records,
structs), so calling it is just a function call: nothing is converted or
marshalled at the boundary.

## Why

- **Lean is the source of truth.** Domain logic lives in one place, written
  in a language where you can *prove* things about it, not just test it.
- **Exactly Lean's semantics.** Lean's `Nat` subtraction stops at zero,
  division by zero is zero, `Int` division is Euclidean, `UInt64` wraps,
  `String.length` counts code points. JavaScript, Ruby, Python, Java, Go and
  Rust all disagree with Lean somewhere. leanto's small per-language runtimes
  restore Lean's behaviour, and shared conformance tests check it.
- **Readable, typed output.** Generated code passes each language's strictest
  checker: `tsc --strict`, `ruby -wc`, `pyright --strict`,
  `javac -Xlint:all -Werror`, `gofmt`/`go vet`/`staticcheck`,
  `cargo clippy -D warnings`. It keeps your names, so it reads sensibly in a
  stack trace and a PR.
- **Built for agents.** Anything outside the supported subset is rejected with
  a source location and a plain explanation, so an agent can fix it and move
  on. Proofs give an unambiguous definition of "done".

## How do we know it's correct?

Proofs cover the Lean; leanto's job is to make sure translation adds no bugs.
Four kinds of checks, all run by `bin/test` (except the corpus):

1. **Conformance vectors.** Lean runs the programs itself and records the
   results; every backend must reproduce them exactly. That includes 240
   simulated [Paxos](Examples/Paxos.lean) runs, 180 [Raft](Examples/Raft.lean)
   runs with crashes and network partitions, and 8,769 semantics edge cases
   (values past 2⁶⁴, division by zero, signed division, wrapping, astral
   characters), in all six languages.
2. **A real-world corpus.** [`corpus/`](corpus/) runs 170 programs from the
   [VERINA](https://github.com/sunblaze-ucb/verina) benchmark through every
   backend against Lean's own outputs. Today 163 of 170 translate (96%), and
   **all 161 that translate and can be run produce Lean's results in all six
   languages**. The other 7 hit unsupported features (2 more translate but
   have no Lean results to compare against)
   ([below](#what-doesnt-work-yet)). The corpus has already found, and we
   fixed, five translation bugs.
3. **Proofs.** [`Specs/`](Specs/) holds short, human-reviewable
   specifications; [`Proofs/`](Proofs/) holds the proofs, checked on every
   build for `sorry` and non-standard axioms:
   - **Paxos agreement:** no two nodes ever choose different values, under
     any message loss, duplication or reordering.
   - **Raft election safety:** at most one leader per term in every
     execution, including crash-restarts.
4. **A model explorer.** `leanto-explore` exhaustively searches the small
   states of a Lean state machine and prints the *shortest* run that breaks
   a property, or shows that two specs differ. It finds deliberately planted
   bugs in Paxos and Raft in seconds. It never claims a proof; it's for the
   cheap questions you want answered before writing one.

## Try it

You need Docker. Everything else (Lean, Node, Ruby, Python, the JDK, Go,
Rust and their checkers) runs inside the dev image, so nothing is installed
on your machine.

```sh
git clone <this repo> && cd leanto
bin/dev --dev lake build                            # builds leanto and the examples
bin/dev --dev lake exe leanto list Examples.Cart    # what's tagged @[leanto]
bin/dev --dev lake exe leanto gen Examples.Cart --to ts --out ../out/ts
bin/dev --dev lake exe leanto gen Examples.Cart --to rb --out ../out/rb
bin/test                                            # every check, in every language
```

leanto's own examples, specs and test inputs are a separate Lake package in
[`dev/`](dev/lakefile.toml) (`--dev` runs a command there), so a project
that requires leanto gets only the `Leanto` library and the `leanto`
command.

`leanto gen <Module> --to ts|rb|py|java|go|rs --out <dir>` writes one file
(or package) per Lean module plus a small runtime. Other commands:

| Command | What it does |
|---|---|
| `leanto list <Module>` | the declarations tagged `@[leanto]` |
| `leanto dump-ir <Module>` | the intermediate representation, as JSON |
| `leanto-explore <model> <query>` | bounded exploration of an example model (`leanto-explore list`; a separate executable) |
| `leanto check Specs Proofs` | every `Spec.*` has a proof, none uses `sorry` or a non-standard axiom (exit 1 otherwise) |
| `leanto summary Specs Proofs` | the specs as Markdown for a PR description: statement, docstring, assumptions, proof status, axioms |

Tag the types and functions you want to export with `@[leanto]`; leanto
follows their dependencies (your own functions and the parts of Lean's
standard library they use) automatically.

`@[leanto]` also checks the declaration while Lean elaborates it, so an
unsupported construct shows up as an error in your editor (and fails
`lake build`) at the attribute, with the message `leanto gen` would give:

```
Fixtures/Unsupported.lean:39:2: error: `Option` of `Option Nat` is not supported yet: generated code represents `none` as `null`, so the nesting would collapse
  in `Fixtures.Unsupported.nested`
```

`set_option leanto.check.warn true` reports warnings instead;
`set_option leanto.check false` turns the check off.

### The demos

[`demo/`](demo/) is a small site with one page per example, each running
the TypeScript leanto generated from it, unedited: the page draws and takes
input, and every decision is generated code. The
[Raft Cluster Console](demo/raft/page.html) runs five nodes on a ring with
packets in flight and live safety checks (crash nodes, partition the
network, deliver or drop packets by hand); there are also Paxos, an OR-Set
CRDT, feature-flag rollouts, money formatting, Luhn and IBAN check digits,
and semantic versions, each with the properties proved about it.

`demo/build [<dir>]` builds it (default `.lake/site`, one self-contained
HTML file per page); open `index.html` in a browser. `bin/test` builds it
too, and `.github/workflows/pages.yml` publishes it to GitHub Pages on every
push to `main` that changes it.

## Using leanto in your project

leanto is a Lake dependency of a Lean project inside your repo. There are
no tags yet: pin a commit (`rev = "<sha>"`) and bump it deliberately, since
generated code can change between versions. [`apps/billing/`](apps/billing/)
in this repo is a complete worked example (a subscription billing app with
specs, proofs, committed generated code and TypeScript and Ruby host code),
and `tests/host/` a minimal one; `bin/test` runs both.

**1. A Lean project in your repo.** For example, as in
[docs/design.md §2](docs/design.md#2-how-it-is-used-target-experience):

```
my-app/
  logic/                    # the Lean project
    lean-toolchain          # leanprover/lean4:v4.36.0
    lakefile.toml
    lake-manifest.json      # written by Lake; commit it
    Billing.lean            # root module: imports the others
    Billing/Refund.lean
  app/logic/generated/      # generated Ruby, committed
  app/javascript/logic/     # generated TypeScript, committed
```

**2. Pin Lean v4.36.0.** `logic/lean-toolchain` must say
`leanprover/lean4:v4.36.0`. leanto reads Lean compiler internals that change
between releases, so it supports exactly the version it was written for; with
any other, building leanto fails with an error naming the version to pin.

**3. Require leanto.** In `logic/lakefile.toml`:

```toml
name = "logic"
defaultTargets = ["Billing"]

[[require]]
name = "leanto"
git = "https://github.com/jordw/leanto.git"
rev = "<commit>"

[[lean_lib]]
name = "Billing"
```

or in `logic/lakefile.lean`:

```lean
import Lake
open Lake DSL

package logic

require leanto from git "https://github.com/jordw/leanto.git" @ "<commit>"

@[default_target]
lean_lib Billing
```

**4. Tag and build.** `import Leanto`, tag the types and functions to export
with `@[leanto]` (their dependencies follow), then run `lake build` in
`logic/`. This builds leanto's library (about half a minute the first time)
but none of leanto's examples, tests or corpus.

```lean
import Leanto

namespace Billing

@[leanto] structure LineItem where
  sku : String
  unitCents : Nat
  qty : Nat

@[leanto] def subtotal (items : List LineItem) : Nat :=
  items.foldl (fun acc i => acc + i.unitCents * i.qty) 0
```

**5. Generate**, from `logic/` (the first `lake exe leanto` builds the
command, about a minute):

```sh
lake exe leanto list Billing                                  # what is tagged
lake exe leanto gen Billing --to rb --out ../app/logic/generated
lake exe leanto gen Billing --to ts --out ../app/javascript/logic
```

| `--to` | writes into `--out` |
|---|---|
| `ts` | one `.ts` file per Lean module (`Billing/Refund.ts`) and `runtime.ts` |
| `rb` | one `.rb` file per module (`billing/refund.rb`, `module Billing::Refund`) and `runtime.rb` |
| `py` | a package (`billing/refund.py`, `__init__.py`, `py.typed`) and `leanto_rt.py` |
| `java` | `billing/Refund.java`-style sources and the runtime package `leanto/rt/` |
| `go` | a Go module (`go.mod`, one package per module, runtime package `rt`); `--module <path>` sets its path (default `leanto.gen`) |
| `rs` | a Cargo crate (`Cargo.toml`, `src/lib.rs`, `src/rt.rs`) |

Each run writes the code reachable from its root module, which can include
translated standard-library code (`init/…`) and leanto helpers (`leanto/…`),
plus the runtime. Use one root module (one that imports the others) per
output directory.

**6. Commit the generated code**, runtime included. The runtime is a small
file written next to the code, so there is no package to install. Files
start with `@generated`; mark the directories as generated (e.g.
`.gitattributes`: `app/logic/generated/** linguist-generated`) and never edit
them by hand. `gen` records what it wrote in `<out>/.leanto-files` (commit
it too) and on the next run removes the files it wrote before but no longer
generates; files it did not write are left alone. A `bin/logic` script:

```sh
#!/bin/sh
# bin/logic: regenerate the code generated from logic/
set -eu
cd "$(dirname "$0")/../logic"
lake build
lake exe leanto gen Billing --to rb --out ../app/logic/generated
lake exe leanto gen Billing --to ts --out ../app/javascript/logic
```

**7. Check it in CI**: regenerate and fail if anything changed.

```yaml
# .github/workflows/logic.yml
name: logic
on: [push, pull_request]
jobs:
  generated-code-is-current:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - name: Install elan (lean-toolchain picks the Lean version)
        run: |
          curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
            | sh -s -- -y --default-toolchain none
          echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
      - uses: actions/cache@v4
        with:
          path: logic/.lake
          key: lake-${{ hashFiles('logic/lean-toolchain', 'logic/lake-manifest.json') }}
      - run: bin/logic
      - name: Generated code matches logic/
        run: |
          git add -A -N app/logic/generated app/javascript/logic
          git diff --exit-code -- app/logic/generated app/javascript/logic
```

**Without Lake: the standalone binary.** `bin/release` builds
`dist/leanto-<version>-<os>-<arch>.tar.gz` (`bin/leanto`, statically linked;
in the dev container this is `linux-<arch>`, and `bin/release --native` builds
for your own machine with your elan). It saves building the command in each
checkout; it still needs the Lean toolchain installed (it reads Init, Std
and Lean's `.olean` files from it) and the host project built with `lake
build` (the project still requires leanto's library for `@[leanto]`, at the
binary's version). Run it in `logic/` or with `--root`:

```sh
leanto --root logic gen Billing --to rb --out app/logic/generated
leanto --version        # leanto 0.1.0 (Lean 4.36.0)
```

It finds the project's build output (`.lake/build/lib/lean`, and that of each
package in `lake-manifest.json`) and the toolchain (`LEAN_SYSROOT`, or `lean
--print-prefix` run in the project, so elan honours its `lean-toolchain`),
and refuses a project whose `lean-toolchain` names another Lean version.

**Not yet:** no tags or published binaries; runtime packages (manifests are
in `runtime/*/`, unpublished); one `--to` per run; JSON codecs outside
TypeScript.

## A realistic app: subscription billing

[`apps/billing/`](apps/billing/) is billing for a SaaS product the way a
real one needs it: plans and seats, mid-cycle plan changes prorated by day,
coupons, sales tax (added or included), account credit, invoices, refunds,
and retries of failed payments, in about 750 lines of Lean across six
modules. `step : Account → Event → Except String (Account × List Action)`
holds every rule; a TypeScript service and a Ruby nightly job call the
generated code and perform the actions it returns (charge a card, email the
customer). Its specs cover rounding, invoice arithmetic, credit
conservation, proration bounds, refunds and dunning, and 122 customer
histories simulated by Lean (some with 88 invoices) come out identically in
all six languages. [Its README](apps/billing/README.md) has the layout.

Writing it found real gaps in leanto, now fixed or recorded in
[docs/findings.md](docs/findings.md): `lake exe leanto` failed in any
project with its own `Specs/`, names were prefixed with the namespace when
it was not the module's, and two common Lean constructs are not yet
translated.

## Examples

Small programs with their specs proved in [`Specs/`](Specs/) and
[`Proofs/`](Proofs/), and Lean-computed vectors replayed in all six languages.

### Feature flags: percentage rollouts

[`Examples/FeatureFlags.lean`](Examples/FeatureFlags.lean): a user's bucket
for a flag is 32-bit FNV-1a over the UTF-8 bytes of `flag ++ ":" ++ userId`,
modulo 100; `inRollout flag userId p` is `bucket < p`. **Proved:** buckets
are below 100, raising `p` only adds users, 0% admits nobody and 100% or more
admits everybody. **Tested:** all six languages put 1,326 flag/user pairs
(ASCII, empty, every UTF-8 length) in Lean's buckets.

```ts
export function fnv1a(bytes: readonly bigint[]): bigint {
  return bytes.reduce((h: bigint, b: bigint): bigint => BigInt.asUintN(32, (h ^ BigInt.asUintN(32, b)) * 16777619n), 2166136261n);
}

export function bucket(flag: string, userId: string): bigint {
  return rt.natMod(fnv1a(Array.from(new TextEncoder().encode(flag + ":" + userId), BigInt)), 100n);
}
```

### Money: formatting and parsing cents

[`Examples/Money.lean`](Examples/Money.lean): `format : Int → String`
(`-123456 ↦ "-$1,234.56"`, `5 ↦ "$0.05"`) and `parse : String → Option Int`.
**Proved:** `parse s = some x` exactly when `s` is `format x` or `format x`
without its separators, so `parse (format x) = some x` for every `x`, and
strings without digits or with separators anywhere else are rejected (no
leading zeros, no `"-$0.00"`).

```python
def format_(cents: int) -> str:
    n = abs(cents)
    ...
    return y + "$" + "".join(list_append_tr(group_thousands(digits(rt.nat_div(n, 100))), rt.list_cons(".", y2)))
```

### Validators: Luhn and IBAN

[`Examples/Validators.lean`](Examples/Validators.lean): `luhnValid`,
`luhnCheckDigit`, `ibanValid` (spaces ignored, mod 97 over the rearranged
string, letters as 10..35) and `ibanCheckDigits`. **Proved:** appending
`luhnCheckDigit s` to digits `s` gives a valid number; changing any one
character of a valid Luhn number makes it invalid; a country code, its
`ibanCheckDigits` and a BBAN of 1–30 digits and capitals always validate.

```rust
pub fn luhn_sum(x: List<Nat>, x2: bool) -> Nat {
    if x.is_empty() { Nat::from(0) } else {
        let head = x[0].clone();
        let tail = x.skip(1);
        let y = if x2 { luhn_double(head) } else { head };
        y + luhn_sum(tail, !x2)
    }
}
```

### Semantic versioning

[`Examples/Semver.lean`](Examples/Semver.lean): `Version.parse` (the semver
2.0.0 grammar: no leading zeros, `-pre.release`, `+build`), `Version.compare`
(precedence), `Version.toString`, and `satisfies range v` for npm-style
ranges (`>=1.2.0 <2.0.0`, `^1.2.3`, `~1.2.3`, `=`, `||`; full versions only,
no `1.x`; pre-releases compare by precedence, without npm's extra
same-tuple rule). Vectors: 69 parses, 1,024 comparisons, 999 range checks.

**Spec** ([`Specs/Semver.lean`](Specs/Semver.lean)): `compare` is a total
preorder (`Std.TransCmp`) whose `.eq` is exactly equal major, minor, patch
and pre-release, and a pre-release ranks below its release; numbers and
identifiers print and parse back. (The whole-string parse/print round trip
is stated but not proved: `String.splitOn` has no library lemmas. The
vectors check it.)

```python
def comparator_test(c: Comparator, v: Version) -> bool:
    o = version_compare(v, c.version)
    x2 = c.op
    match x2:
        case "lt":
            return ordering_is_lt(o)
        case "le":
            return ordering_is_le(o)
        ...
```

### Observed-remove set (CRDT)

[`Examples/ORSet.lean`](Examples/ORSet.lean): replicas of a set of strings
that add and remove independently and merge states in any order. Each add
carries a unique tag (replica id, counter); the state is two `Std.HashSet`s
of `(element, tag)`: every add seen, and every add seen removed. Vectors:
120 seeded runs of 1 to 4 replicas (2,964 adds, removes and merges); every
language ends with Lean's element sets.

**Spec** ([`Specs/ORSet.lean`](Specs/ORSet.lean)): `merge` is commutative,
associative and idempotent up to set equality (and respected by every
observation); an add survives any concurrent remove that had not seen its
tag, while a remove deletes every add it had seen; and in every execution
tags are unique, so add-wins holds between any two replicas.

```rust
pub fn state_merge(a: State, b: State) -> State {
    State { adds: a.adds.union(&b.adds), removed: a.removed.union(&b.removed) }
}
```

## Using leanto from TypeScript

The generated code is ordinary TypeScript over plain values: you import it
and call it inside your app's process. Nothing is serialized, and the app
has no dependency on Lean or on any package.

### Generate it and commit it

```sh
leanto gen MyApp.Domain --to ts --out src/gen           # or --ts-imports js|bare, below
```

This writes one `.ts` file per Lean module (`src/gen/MyApp/Domain.ts`, plus
the parts of Lean's library you use, under `src/gen/Init/…`) and
`src/gen/runtime.ts`, a single file with no dependencies. Commit `src/gen`
and regenerate it in the same change as the Lean it comes from (in CI,
regenerate and `git diff --exit-code src/gen` to catch drift). Mark it
`linguist-generated` in `.gitattributes` and leave it out of your linter and
formatter: every file starts with `// @generated … Do not edit.`

### Import style and tsconfig

`--ts-imports` picks how generated files import one another (and the
runtime):

| `--ts-imports` | Specifiers | Use with |
|---|---|---|
| `ts` (default) | `./Domain.ts` | Vite, Bun, Deno, Node 22.18+/23.6+ running `.ts` directly, `tsx`; `tsc --noEmit` with `"allowImportingTsExtensions": true` |
| `bare` | `./Domain` | bundlers (Vite, webpack, esbuild, Next.js); `tsc` with `"moduleResolution": "bundler"` |
| `js` | `./Domain.js` | `tsc` emitting ESM for Node: `"module"`/`"moduleResolution": "nodenext"` (or `node16`) and `"type": "module"` |

Each is checked by `bin/test` ([`tests/imports/`](tests/imports/): `tsc
--noEmit` with bundler resolution for `bare`; `tsc` emit with `nodenext`,
then `node` on the output, for `js`; [`tests/ts/`](tests/ts/) for `ts`). The
generated code is ES2022 modules with `bigint` literals, so it needs
`"target": "es2020"` or later. It type-checks under the strictest settings
(`strict`, `noUncheckedIndexedAccess`, `exactOptionalPropertyTypes`,
`noUnusedLocals`/`Parameters`, `verbatimModuleSyntax`,
`erasableSyntaxOnly`), so your tsconfig needs no exceptions for it.

### Calling generated code

Every `@[leanto]` function is an exported function with the Lean name
(namespaces joined by `_`: `Cluster.agrees` is `Cluster_agrees`), and its
doc comment points back to the Lean source. Values are what you would
write by hand (docs/design.md §3.3):

```ts
import { subtotal, type LineItem } from "./gen/Examples/Cart.ts";
import * as rt from "./gen/runtime.ts";

const items: LineItem[] = [{ sku: "a", unitCents: rt.nat(req.cents), qty: 3n }];
const total: bigint = subtotal(items);
```

- structures are `readonly` interfaces: build them as object literals;
- enum-like inductives are string unions (`"basic" | "gold"`), other
  inductives are unions tagged by `tag` (`{ tag: "circle", r: 2n }`;
  a Lean field named `tag` is `tag_`): `switch (v.tag)` narrows them;
- `Option α` is `α | null`; `Except ε α` is `{ ok: a } | { error: e }`
  (`rt.Except`); `α × β` is a `readonly [A, B]` tuple; `List`/`Array` are
  `readonly A[]`;
- `HashMap`/`HashSet` are `ReadonlyMap`s (a set maps to `undefined`). Keys
  compare by value: build a map whose keys are objects or tuples with
  `rt.mapOf(entries)`, not `new Map`, which compares objects by identity;
- functions never modify their arguments and keep no state between
  calls; values they return can be shared freely;
- `panic!` and out-of-range `xs[i]!` behave as in Lean: print the message
  (`console.error`) and go on with the type's default, they do not throw.

### `bigint` at the boundary

`Nat`, `Int` and `UInt8`…`UInt64` are `bigint`, always: that is what makes
`3 - 5 = 0`, wrapping and values past 2⁵³ come out as in Lean. Convert where
your app's numbers come in and go out, with the runtime's checked helpers:

| Helper | Does |
|---|---|
| `rt.nat(n: number \| bigint \| string): bigint` | a `Nat` from input; throws a `RangeError` on a negative, fractional, `NaN` or unsafe (> 2⁵³ − 1) `number`, or a string that is not decimal digits |
| `rt.int(n: number \| bigint \| string): bigint` | the same for `Int` (negatives allowed) |
| `rt.toNumber(b: bigint): number` | back to `number`, for indices, UI or JSON; throws a `RangeError` outside ±`Number.MAX_SAFE_INTEGER` instead of rounding |

Do not pass `number`s where `bigint`s are expected (`tsc` rejects it), and
do not use `Number(b)` on results that can be large: `rt.toNumber` says when
they are. `JSON.stringify` throws on `bigint`, so convert before
serializing (`String(b)` keeps every digit). Pass `UInt8`…`UInt64`
arguments in range (`0n ≤ v < 2n ** 64n` for `UInt64`): generated code wraps
its own arithmetic the way Lean does, but takes its inputs as given.

### JSON, when values leave the process

Values never need to be serialized to call generated code. To store them or
send them over the wire, `leanto gen --to ts` also writes a codec file next
to each module with types (`--no-codecs` leaves them out), following
[docs/design.md §3.5](docs/design.md): numbers as decimal strings,
structures as objects, unions with a `"tag"`, maps as sorted `[key, value]`
arrays.

```ts
import { LineItemCodec, decodeLineItem, encodeLineItem } from "./gen/Examples/Cart.codec.ts";
import { PairCodec } from "./gen/Fixtures/Spike.codec.ts";
import * as rt from "./gen/runtime.ts";

const item = decodeLineItem(JSON.parse(body));   // throws rt.DecodeError: "$.qty: expected a Nat …"
JSON.stringify(encodeLineItem(item));            // {"sku":"a","unitCents":"250","qty":"3"}
const items = rt.listCodec(LineItemCodec);   // codecs compose: rt.optionCodec, rt.mapCodec, …
const pair = PairCodec(rt.natCodec);   // a generic type takes its parameters' codecs
```

The same JSON comes out of Lean with `deriving Leanto.EncodeJson`
(`Leanto.encodeJson v`), character for character: that is what the TS
codecs are tested against.

## What doesn't work yet

From the corpus (7 of 170 programs do not translate):

- **`HashMap`/`HashSet` operations that depend on iteration order**
  (`toList`, `fold`, `keys`, `for` over a map): rejected with an error
  naming the operation, because Lean's order comes from its hash table
  layout and history, which host maps do not reproduce. Membership,
  insertion, removal, size, `∪`, `∩`, `\`, `filter`, `all`, `any`, `==`,
  `ofList` and `insertMany` work, keys can be pairs, structures and enums,
  and `toList`/`keys`/`values` are allowed when the list only reaches
  order-blind consumers (`HashSet.ofList (s.toList.map f)`, `any`,
  `length`). Otherwise keep a list of the keys alongside the map (4
  programs).
- **`Float`** (2 programs; excluded on purpose, see below).
- **Structures with instance parameters** (`structure Map (K V) [BEq K]`,
  a dependent type; 1 program).

Strings and characters are supported as whole-string operations
(`toList`, `String.mk`, `push`, `splitOn`, `Char` as a code point in every
language); functions on `String.Pos` (UTF-8 byte positions) are not mapped.
`panic!` and the `!` accessors print Lean's message to stderr and return the
type's `default`, as Lean does.

Also: nested and mutual inductive types (trees whose nodes hold lists of
children), dependent types (`Fin n`, `Vector α n`), nested `Option` in
TypeScript/Ruby/Python, deep non-tail recursion (host stack limits), and
JSON codecs outside TypeScript. `Float`, `IO` and `partial`
definitions are excluded on purpose: effects belong in your app.

Performance: append-heavy loops can be quadratic in the garbage-collected
targets (Rust's copy-on-write lists avoid this). The full list is in
[`docs/findings.md`](docs/findings.md).

## How it works

```
Lean source (@[leanto]) ─▶ LCNF (Lean's typed compiler IR) ─▶ Core IR ─▶ TS · Ruby · Python · Java · Go · Rust
```

leanto asks Lean's compiler for its early, still-typed intermediate form
(LCNF), lowers it to a small statement-based IR (about twenty constructs),
and prints that IR in each language. All of leanto, the backends included,
is written in Lean. Design, decisions and the reasoning behind them are in
[`docs/design.md`](docs/design.md); what was learned along the way is in
[`docs/findings.md`](docs/findings.md).

## Repository layout

| Path | Contents |
|---|---|
| `Leanto/` | the compiler: `Lcnf.lean` (input), `IR.lean`, `Lower.lean`, `Backend/` (one file per language), `Explore/` (the explorer) |
| `Main.lean` | the `leanto` command line |
| `dev/` | the Lake package for everything below that is not leanto itself (examples, fixtures, specs, proofs, corpus, explorer); the root package is only `Leanto` and `leanto` |
| `runtime/` | the small runtime each language's generated code uses |
| `Examples/` | Cart, Paxos, Raft, FeatureFlags, Money and Validators, plus explorer models (`Examples/Explore/`) |
| `Specs/`, `Proofs/` | specifications and their proofs |
| `apps/billing/` | a realistic app built on leanto, laid out as a host repository would be |
| `Fixtures/` | test inputs, including the semantics edge cases and expected errors |
| `tests/` | generated-code snapshots and each language's test suite; `tests/vectors/` computes the expected values with Lean |
| `corpus/` | the VERINA measurement (`bin/corpus`, about 30 minutes) |
| `demo/` | the demo site: one page per example (`demo/build`) |
| `bin/` | `dev` (run anything in the dev container), `test`, `corpus`, `release` (a standalone binary) |
| `docs/` | design and findings |

## Contributing

The bar for every change is `bin/test`, which must pass twice in a row: it
builds everything, compares generated code against committed snapshots
(`bin/test --update` rewrites them; review the diff, since it *is* the change
in generated code), runs every language's checker and tests, and replays the
conformance vectors.

- **Adding a language:** a backend is one file in `Leanto/Backend/` plus a
  runtime in `runtime/<lang>/`. Port the tests in `tests/ts/`, replay
  `tests/vectors/`, and add the language to `bin/test` and `bin/corpus`. The
  Ruby backend (`Leanto/Backend/Ruby.lean`) is the shortest to read.
- **Closing a gap:** pick one from `corpus/REPORT.md`, add a minimal case to
  `Fixtures/`, fix it in `Leanto/Lower.lean` so every backend benefits, and
  rerun `bin/corpus --only <task>`.
- **Specs and proofs:** a spec is a `def … : Prop` in a `Spec` namespace in
  `Specs/`; its proof is a theorem in `Proofs/` whose type is exactly that
  spec (import the new proof file in `Proofs/Axioms.lean`). `leanto check
  Specs Proofs` must pass (`bin/dev --dev lake exe leanto --root .. check
  Specs Proofs`, or `bin/test`); a spec checked only by tests is marked
  `@[leanto_unproved]`. Paste `leanto summary Specs Proofs` into the PR
  description when specs change.
- **Unsupported constructs:** add the case to `Fixtures/Unsupported.lean`
  under `#guard_msgs`, with the error `@[leanto]` reports.
- **Semantics:** never hand-write an expected value. Compute it with Lean
  (see `tests/vectors/*.lean`).

## Roadmap

- Close the remaining corpus gaps: iteration over hash maps in Lean's order
  (or a sorted-order alternative), and a general specialisation of
  monadic library code to `Id` (today a few such functions are mapped natively).
- JSON codecs in Ruby, Python, Java, Go and Rust (TypeScript has them), so
  generated types can cross process and language boundaries.
- Effects as data (`Step` workflows), so multi-step workflows with I/O can be
  written and proved in Lean while the app performs the I/O.
- The agent loop: checks that every spec has a proof, spec summaries in PRs,
  and replaying production incidents as tests.
- Packaging: a `leanto` binary and per-language runtime packages.

## License

[MIT](LICENSE). The vendored VERINA corpus keeps its own license
(Apache-2.0, see [`corpus/README.md`](corpus/README.md)).
