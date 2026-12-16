<p align="center"><img src="docs/logo.svg" alt="leanto: a lean-to shelter with a fire inside" width="140"></p>

# leanto

**leanto translates Lean into TypeScript, Ruby, Python, Java, Go and Rust.
Write a business rule once in Lean, prove it correct, and call it from your
app.**

[Lean](https://lean-lang.org) is a programming language with a built-in
proof checker. You can write a billing rule, state a property such as "a
refund never exceeds what was paid", and prove that it holds for every
input, not only the ones you tested.

leanto turns that Lean into readable source code in your app's language.
The generated code gives the same results as the Lean it came from, your
app calls it like any other function, and Lean isn't needed at runtime.

## Features

- **One definition, every language.** Front end and back end run code
  generated from the same Lean, so they can't disagree.
- **Proved for every input.** A refund never exceeds what was paid; a
  cluster never elects two leaders in one term. Tests only cover the cases
  you thought of.
- **Lean's arithmetic everywhere.** No overflow, `3 - 5` on naturals is
  `0`, and division by zero gives zero, in every language.
- **Readable output.** Your names, and clean under each language's
  strictest checker (tsc strict, pyright strict, clippy, javac with
  warnings as errors, staticcheck, `ruby -w`).
- **Contracts in the code.** With `--proofs`, each generated function's
  doc comment says which specs constrain it and whether each is proved,
  proved under stated assumptions, explored within bounds or only tested,
  and which arguments are checked at the call, in the same words in every
  language. `leanto contract` prints the same as JSON for review, and
  `--require-spec` (or `=all`: every spec proved) fails a build with an unproved public function;
  `--require-proved` is the strict translation gate, in the languages with a backend proof (today TypeScript, Rust, Go, Java, Ruby); `leanto list --subset` says beforehand which functions are in the [provable subset](docs/provable-subset.md)
  ([guide](docs/guide.md#contracts-what-a-generated-function-guarantees)).
- **JSON for public APIs.** `--json api` adds codecs that write
  `UInt8`/`UInt16`/`UInt32` and `Nat53` as JSON numbers and string-keyed
  maps as objects (`Nat` and `Int` stay strings of digits), and decode with
  Lean's errors, word for word, in every language
  ([TypeScript notes](docs/typescript.md#api-json-leanto-gen---json-api)).
- **Model checking.** Tag a state machine `@[leanto_explore]` and
  `leanto explore` prints the shortest run, within small bounds, that
  breaks a property ([guide](docs/guide.md#exploring-your-own-state-machines)).
- **Made for AI-written code.** An agent writes the Lean and the proofs;
  you review only the statements of what is proved. Anything leanto can't
  translate fails with an error at the Lean line.

[The demo site](https://jordw.github.io/leanto/) runs generated code in
your browser: a billing portal, a Raft cluster and a feature-flag rollout,
each with what has been proved about it ([source](demo/)).

## A small example

You write Lean and mark what your app calls with `@[leanto]`:

```lean
@[leanto] structure LineItem where
  sku       : String
  unitCents : Nat
  qty       : Nat

@[leanto] def subtotal (items : List LineItem) : Nat :=
  items.foldl (fun acc i => acc + i.unitCents * i.qty) 0
```

One command per language turns that into code you can read. The tagged
declarations become the public API, and any helpers they use are generated
as private code.

**TypeScript**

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

**Ruby**

```ruby
LineItem = ::Data.define(:sku, :unit_cents, :qty)

def subtotal(items)
  items.reduce(0) { |acc, i| acc + i.unit_cents * i.qty }
end
```

**Python**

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

**Java**

```java
public record LineItem(
    String sku, BigInteger unitCents, BigInteger qty) {}

public static BigInteger subtotal(List<LineItem> items) {
  return Rt.foldl(items, BigInteger.ZERO,
      (BigInteger acc, LineItem i) ->
          acc.add(i.unitCents().multiply(i.qty())));
}
```

**Go**

```go
type LineItem struct {
	Sku       string
	UnitCents rt.Nat
	Qty       rt.Nat
}

func Subtotal(items []LineItem) rt.Nat {
	return rt.Foldl(items, rt.NatOf(0),
		func(acc rt.Nat, i LineItem) rt.Nat {
			return acc.Add(i.UnitCents.Mul(i.Qty))
		})
}
```

**Rust**

```rust
pub struct LineItem {
    pub sku: String,
    pub unit_cents: Nat,
    pub qty: Nat,
}

pub fn subtotal(items: List<LineItem>) -> Nat {
    items.fold(Nat::from(0), |acc, i| acc + i.unit_cents * i.qty)
}
```

The generated code takes and returns your language's own types, so there
are no wrappers to convert. Each type also gets a JSON encoder and decoder
whose output is byte-for-byte what Lean writes, which lets services in
different languages exchange values.

The prices here are `Nat`, Lean's natural numbers. They never overflow, so
they become big integers in each language. Ids, counts, quantities and
timestamps that stay below 2⁵³ don't need that. Declare them as
`Leanto.Nat53` and they become plain `number`s, `long`s and `u64`s, with
nothing to convert
([guide](docs/guide.md#numbers-nat-or-nat53-for-ids-counts-and-times)).

## Quick start

Each leanto release works with one Lean release. For [v0.7.3](https://github.com/jordw/leanto/releases/tag/v0.7.3)
that is Lean v4.36.0, and the script below pins it for you. Release
binaries are available for macOS (Apple silicon) and Linux (x64, arm64).

In your project's directory (a TypeScript project with a `package.json`, or
Ruby, Python, Go, Rust or Java):

```sh
curl -sSfL https://raw.githubusercontent.com/jordw/leanto/v0.7.3/init.sh | sh
```

For a TypeScript project, the script:

- installs [elan](https://github.com/leanprover/elan), Lean's version
  manager, if it is missing (it asks first, and nothing needs sudo);
- creates a Lean project in `logic/` with an example rule, a theorem about
  it, and the theorem's proof;
- adds `npm run logic:gen`, `npm run logic:check`, a CI check, and
  instructions for coding agents (`AGENTS.md`, `CLAUDE.md`);
- generates the TypeScript into `src/logic/`.

Running it again only adds what is missing. The script is
[short](init.sh), so read it before piping it to `sh`. Its options
(`--lang`, `--dir`, `--out`, `--name`, `--yes`, `--force`) are in
[docs/guide.md](docs/guide.md#quick-start-leanto-init). To get the
development version, run `…/main/init.sh | sh -s -- --ref main`.

## Using it in your own project

Your Lean code lives in a small Lean project in your repository, next to
the app that uses it. The [quick start](#quick-start) sets this up for you.
Done by hand, it comes to four steps:

1. Create the Lean project, pinned to Lean v4.36.0, and add leanto as a
   dependency.
2. Write your rules and proofs. Mark the types and functions your app calls
   with `@[leanto]`. Use `@[leanto private]` to check that a helper
   translates, in your editor, without making it public.
3. Run `leanto gen` for each language your app uses, through Lake or with the
   standalone binary from a
   [release](https://github.com/jordw/leanto/releases). Commit the generated
   code.
4. In CI, regenerate the code and fail if anything changed, so it never goes
   stale.

[docs/guide.md](docs/guide.md) walks through each step, with files to copy.
For a complete example, read [`apps/billing/`](apps/billing/): subscription
billing in Lean, its proofs, and the TypeScript and Ruby code that uses it.
There are also notes for each language: [TypeScript](docs/typescript.md),
[Go](docs/go.md), [Ruby](docs/ruby.md), [Python](docs/python.md),
[Java](docs/java.md).

### The runtime

By default, each language's runtime is a small file written next to the
generated code. If an app has several generated trees, use
`leanto gen --runtime package` to import an installed runtime instead
([guide](docs/guide.md#install-the-runtime)):

| Language | Install the runtime (leanto 0.7.3 forms) |
|---|---|
| TypeScript | `npm install --save-exact https://github.com/jordw/leanto/releases/download/v0.7.3/leanto-runtime-0.7.3.tgz` |
| Go | `go get github.com/jordw/leanto/runtime/go@v0.7.3` |
| Rust | `leanto-runtime = { git = "https://github.com/jordw/leanto", tag = "v0.7.3", default-features = false }` (written into the generated `Cargo.toml`, with `features = ["bigint"]` when the code uses `Nat` or `Int`) |
| Python (3.12+) | `pip install "leanto-runtime @ git+https://github.com/jordw/leanto@v0.7.3#subdirectory=runtime/py"` |
| Ruby | `gem "leanto-runtime", "~> 0.7.3"` (RubyGems, once published) or the git form `gem "leanto-runtime", git: "https://github.com/jordw/leanto", tag: "v0.7.3", glob: "runtime/rb/*.gemspec"` |
| Java | `com.github.jordw:leanto:v0.7.3` from `https://jitpack.io` |

**Rust, `--runtime package`.** This works from 0.7.0 on, the first release
whose tag names the crate `leanto-runtime`. Earlier releases do not
resolve: their tags predate the crate's rename (it had another name in 0.6.0),
so with them generate Rust with the default `--runtime file`, which writes
the runtime into the crate and needs no registry.

The runtime's version always matches leanto's, and the generated code
checks it. The TypeScript runtime is also on npm as `@leanto/runtime`.
The Rust runtime is on crates.io as `leanto-runtime` from 0.7.0 on, uploaded by
each release; the Rust form above still installs it from the repository at
the tag, which is what the generated `Cargo.toml` writes. The Python runtime
is packaged for PyPI (`leanto-runtime`) and the Ruby runtime as a RubyGems
gem, each published by its release once trusted publishing is enabled for it
(docs/releasing.md, step 6). Maven Central is planned.

### Trying the examples

You only need Docker. Lean and all six languages, with their checkers, run
in a container:

```sh
git clone https://github.com/jordw/leanto.git && cd leanto
bin/dev --dev lake build                            # build leanto and its examples
bin/dev --dev lake exe leanto gen Examples.Cart --to ts --out ../out/ts
bin/dev --dev lake exe leanto gen Examples.Cart --to rb --out ../out/rb
bin/test                                            # run every check in every language
```

## How we know the generated code is right

Your proofs cover the Lean code, not the code leanto generates from it.
Tests cover that gap by comparing the generated code with Lean.

Every expected result comes from Lean, which evaluates each test case and
records what it returns. None are written by hand. The test cases include
420 simulated Paxos and Raft runs, 122 simulated billing customers, and
thousands of arithmetic edge cases. Others are chosen to break naive
translations: recursion 20,000 levels deep (linear) and 100,000 deep (tree
and mutual), numbers above 2⁶⁴, and strings with characters of every UTF-8
width.

The generated code in all six languages must reproduce every result
exactly, and pass each language's strictest type checker and linter.
Every change to leanto must pass all of this before it is merged.

Every week, leanto is also run on the 170 programs of the
[VERINA](https://github.com/sunblaze-ucb/verina) benchmark, and the output
in each language is compared with Lean's. Every program that translates
and runs gives Lean's results in all six languages
([corpus/REPORT.md](corpus/REPORT.md)).

## What it can't do yet

- **`IO` and `partial` definitions.** Side effects belong in your app, and
  nothing can be proved about a `partial` function.
- **`Float32`.** `Float` (IEEE-754 binary64) is supported and matches Lean
  on every edge case. The exception is `Float.pow`, which uses the host's
  `pow` and can differ in the last bit between platforms.
- **Iterating a hash map in Lean's order.** That order depends on Lean's
  hash table internals. Membership, insertion, set operations and the rest
  work.
- **Types that depend on values**, other than `Fin n` and `Vector α n`.

One limitation costs time and leaves the results alone: in-place updates of
some shared arrays. Maps are always updated in place. Arrays are too, when
nothing else holds the old value, including a state record passed through
step functions. But an array that is also captured by a closure, taken
apart by a `match`, or passed to a function that doesn't update it is
copied on its next update, where Lean might have updated it in place. The
results are the same, and you pay for the copy.

The full list, with workarounds, is in [docs/limitations.md](docs/limitations.md).

## How it works

```
your Lean ──▶ Lean checks it ──▶ leanto reads the checked definitions ──▶ small typed IR ──▶ six languages
```

leanto is written in Lean and runs inside it. It reads your `@[leanto]`
definitions after Lean has checked them, using Lean's public
metaprogramming API rather than compiler internals. It simplifies them into
a small statement-based language of about twenty constructs, then prints
that in each target language. The design is in
[docs/design.md](docs/design.md), and what we learned building it is in
[docs/findings.md](docs/findings.md).

## More

| | |
|---|---|
| [docs/guide.md](docs/guide.md) | setting up a project, the commands, exploring state machines, errors in your editor |
| [docs/workflows.md](docs/workflows.md) | workflows with effects as pure state machines, trace recording, `leanto replay` ([`apps/refund/`](apps/refund/) runs one) |
| [docs/adapters.md](docs/adapters.md) | database rows <-> generated types, with a schema check ([`apps/billing/`](apps/billing/) has a SQLite worked example) |
| [docs/agents.md](docs/agents.md) | a `CLAUDE.md` snippet for repositories that use leanto |
| [docs/examples.md](docs/examples.md) | the example programs and what is proved about each |
| [docs/limitations.md](docs/limitations.md) | what is not supported, in detail |
| [docs/assumptions.md](docs/assumptions.md) | assumption kits: what a proof assumes about the network and storage |
| [CONTRIBUTING.md](CONTRIBUTING.md) | how to work on leanto, and the repository layout |
| [CHANGELOG.md](CHANGELOG.md) | what changed, and the versioning policy |

Adapters between database rows and the generated types have a worked
example with a schema check in [`apps/billing/`](apps/billing/)
([docs/adapters.md](docs/adapters.md)); generating the adapter from the
schema is the next step. The other thing still next is support for the Lean
features the benchmark finds missing.

## Contributing

Contributions are welcome, and [CONTRIBUTING.md](CONTRIBUTING.md) explains
how. The bug report we most want is generated code that gives a different
answer from Lean. Please file it with the "Wrong output" issue template.
For security issues, see [SECURITY.md](SECURITY.md).

## License

[MIT](LICENSE). The vendored VERINA benchmark keeps its own license
(Apache-2.0, see [corpus/README.md](corpus/README.md)).
