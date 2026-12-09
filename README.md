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

> **Status: early.**
>
> - leanto supports part of Lean. Code it can't translate is rejected with
>   an error that points at the Lean line.
> - A subscription billing app, Paxos, Raft and 164 programs from a public
>   benchmark give Lean's results in all six languages.
> - It requires exactly Lean v4.36.0. [v0.6.0](https://github.com/jordw/leanto/releases/tag/v0.6.0)
>   has binaries for macOS (Apple silicon) and Linux (x64, arm64).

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

One command per language generates readable code. The tagged declarations
become the public API, and any helpers they use are generated as private
code.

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

The generated code takes and returns your language's own types, with no
wrappers to convert. Each type also gets a JSON encoder and decoder whose
output is byte-for-byte what Lean writes, so services in different languages
can exchange values.

The prices here are `Nat`, Lean's natural numbers. They never overflow, so
they become big integers in each language. For ids, counts, quantities and
timestamps that stay below 2⁵³, declare them as `Leanto.Nat53` instead. They
become plain `number`s, `long`s and `u64`s, with nothing to convert
([guide](docs/guide.md#numbers-nat-or-nat53-for-ids-counts-and-times)).

## Quick start

In your project's directory (a TypeScript project with a `package.json`, or
Ruby, Python, Go, Rust or Java):

```sh
curl -sSfL https://raw.githubusercontent.com/jordw/leanto/v0.6.0/init.sh | sh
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

## Why you might want this

- **One definition for every service.** If your front end and back end both
  calculate prices, they will eventually disagree. Generate both from the
  same Lean.
- **Proofs cover every input.** For example, that a refund never exceeds
  what was paid, or that a cluster never elects two leaders in one term.
  Tests cover only the cases you thought of.
- **Lean's arithmetic in every language.** Lean's numbers never overflow,
  `3 - 5` on naturals is `0`, and dividing by zero gives zero. Every
  mainstream language differs from Lean on at least one of these, so a small
  runtime ships with the generated code to match Lean.
- **Reviewable output.** The generated code keeps your names and passes each
  language's strictest checker (tsc strict, pyright strict, clippy, javac
  with warnings as errors, staticcheck, `ruby -w`).
- **Bounded model checking.** Tag a state machine `@[leanto_explore]`, and
  `leanto explore` tries every run up to small bounds. It prints the
  shortest run that breaks a property
  ([guide](docs/guide.md#exploring-your-own-state-machines)).
- **Suited to AI-written code.** An agent can write the Lean and the proofs,
  and a person reviews only the short statements of what is proved. When
  leanto can't translate something, it reports the Lean line to change.

[The demo site](https://jordw.github.io/leanto/) runs unmodified generated
code in your browser. It has a billing portal, a Raft cluster and a
feature-flag rollout, each with a list of what has been proved about it.
The source is in [`demo/`](demo/).

## Using it in your own project

The [quick start](#quick-start) sets this up. Your Lean code lives in a small
Lean project in your repository, next to the app that uses it:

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

By default, each language's runtime is a small file written next to the
generated code. If an app has several generated trees, use
`leanto gen --runtime package` to import an installed runtime instead
([guide](docs/guide.md#install-the-runtime)):

| Language | Install the runtime (leanto 0.6.0 forms) |
|---|---|
| TypeScript | `npm install --save-exact https://github.com/jordw/leanto/releases/download/v0.6.0/leanto-runtime-0.6.0.tgz` |
| Go | `go get github.com/jordw/leanto/runtime/go@v0.6.0` |
| Rust | `leanto-rt = { git = "https://github.com/jordw/leanto", tag = "v0.6.0" }` (written into the generated `Cargo.toml`) |
| Python (3.12+) | `pip install "leanto-runtime @ git+https://github.com/jordw/leanto@v0.6.0#subdirectory=runtime/py"` |
| Ruby | `gem "leanto-runtime", git: "https://github.com/jordw/leanto", tag: "v0.6.0", glob: "runtime/rb/*.gemspec"` |
| Java | `com.github.jordw:leanto:v0.6.0` from `https://jitpack.io` |

The runtime's version always matches leanto's, and the generated code
checks it. The TypeScript runtime is also on npm as `@leanto/runtime`.
Packages on crates.io, PyPI, RubyGems and Maven Central are planned.

[docs/guide.md](docs/guide.md) walks through each step, with files to copy.
[`apps/billing/`](apps/billing/) is a complete example: subscription
billing in Lean, its proofs, and the TypeScript and Ruby code that uses it.
There are notes for each language: [TypeScript](docs/typescript.md),
[Go](docs/go.md), [Ruby](docs/ruby.md), [Python](docs/python.md),
[Java](docs/java.md).

To try the examples, you only need Docker. Lean and all six languages, with
their checkers, run in a container:

```sh
git clone https://github.com/jordw/leanto.git && cd leanto
bin/dev --dev lake build                            # build leanto and its examples
bin/dev --dev lake exe leanto gen Examples.Cart --to ts --out ../out/ts
bin/dev --dev lake exe leanto gen Examples.Cart --to rb --out ../out/rb
bin/test                                            # run every check in every language
```

## How we know the generated code is right

Proofs are about the Lean code. To check that translation doesn't change
its behaviour, four kinds of tests run on every change:

- **Expected values from Lean.** Lean evaluates every example and records
  the results: 420 simulated Paxos and Raft runs, 122 simulated billing
  customers, and thousands of arithmetic edge cases. The generated code in
  every language must reproduce each result exactly.
- **A public benchmark.** All 170 programs from the
  [VERINA](https://github.com/sunblaze-ucb/verina) benchmark are generated
  in every language, and their output is compared with Lean's. Every program
  that translates and runs gives Lean's results in all six languages
  ([corpus/REPORT.md](corpus/REPORT.md)).
- **Stress inputs.** Recursion 20,000 levels deep (linear) and 100,000 deep
  (tree and mutual), numbers above 2⁶⁴, and strings with characters of every
  UTF-8 width.
- **Strict checkers.** All generated code passes each language's strictest
  type checker and linter.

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
- **In-place updates of some shared arrays.** Maps are always updated in
  place. Arrays are too, when nothing else holds the old value, including a
  state record passed through step functions. An array that is also
  captured by a closure, taken apart by a `match`, or passed to a function
  that doesn't update it is copied on its next update. Lean might update it
  in place. The results are the same, but the copy costs time.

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
| [docs/agents.md](docs/agents.md) | a `CLAUDE.md` snippet for repositories that use leanto |
| [docs/examples.md](docs/examples.md) | the example programs and what is proved about each |
| [docs/limitations.md](docs/limitations.md) | what is not supported, in detail |
| [docs/assumptions.md](docs/assumptions.md) | assumption kits: what a proof assumes about the network and storage |
| [CONTRIBUTING.md](CONTRIBUTING.md) | how to work on leanto, and the repository layout |
| [CHANGELOG.md](CHANGELOG.md) | what changed, and the versioning policy |

**Next:** adapters between your database rows and the generated types,
checked against your schema, and support for the Lean features the
benchmark still finds missing.

## Contributing

Contributions are welcome. See [CONTRIBUTING.md](CONTRIBUTING.md). The most
useful bug report is generated code that gives a different answer from
Lean. Please file it with the "Wrong output" issue template. For security
issues, see [SECURITY.md](SECURITY.md).

## License

[MIT](LICENSE). The vendored VERINA benchmark keeps its own license
(Apache-2.0, see [corpus/README.md](corpus/README.md)).
