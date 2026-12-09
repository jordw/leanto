<p align="center"><img src="docs/logo.svg" alt="leanto: a lean-to shelter with a fire inside" width="140"></p>

# leanto

**Write the rules your app depends on once, in Lean. Prove they are right.
Use them from TypeScript, Ruby, Python, Java, Go or Rust.**

[Lean](https://lean-lang.org) is a programming language that can also check
proofs. Write a billing rule, state "a refund never exceeds what was paid",
and Lean verifies it for every possible input, not just the ones you tested.
leanto turns that Lean code into ordinary, readable code in your app's
language, which behaves exactly like the Lean. Your app calls it like any
other function, and nothing from Lean ships with your app.

> **Status: early, but real.** A full subscription billing app, Paxos, Raft,
> and 164 programs from a public benchmark produce the same results as Lean
> in all six languages. Only part of Lean is supported, and leanto needs
> exactly Lean v4.36.0. [v0.6.0](https://github.com/jordw/leanto/releases/tag/v0.6.0)
> has binaries for macOS (Apple silicon) and Linux (x64, arm64).

## Quick start

In your project's directory (a TypeScript project with a `package.json`, or
Ruby, Python, Go, Rust or Java):

```sh
curl -sSfL https://raw.githubusercontent.com/jordw/leanto/v0.6.0/init.sh | sh
```

It installs [elan](https://github.com/leanprover/elan), Lean's version
manager, if you don't have it (it asks first; nothing needs sudo), creates a
Lean project in `logic/` with an example rule, a promise about it and its
proof, adds `npm run logic:gen` and `npm run logic:check`, a CI check and
instructions for coding agents (`AGENTS.md`, `CLAUDE.md`), then generates
the TypeScript into `src/logic/`. It is safe to run again: it only adds what
is missing. The script is [short](init.sh); read it before piping it to
`sh`. Options (`--lang`, `--dir`, `--out`, `--name`, `--yes`, `--force`) are
in [docs/guide.md](docs/guide.md#quick-start-leanto-init), and
`…/main/init.sh | sh -s -- --ref main` picks the development version.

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

One command per language generates code you can read and review. The tagged
declarations are the public API; the helpers they use are generated too, as
private code.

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

The generated code takes your language's ordinary values, so calling it is a
function call. Each type also gets a JSON encoder and decoder that write
exactly what Lean writes, so values can travel between services in different
languages.

Prices here are `Nat`, Lean's natural numbers, which never overflow, so they
become each language's big integers. For ids, counts, quantities and
timestamps below 2⁵³, declare `Leanto.Nat53` instead and get plain
`number`s, `long`s and `u64`s, with nothing to convert at the boundary
([guide](docs/guide.md#numbers-nat-or-nat53-for-ids-counts-and-times)).

## Why you might want this

- **Rules that can't drift.** If your front end and back end both work out
  prices, sooner or later they disagree. Generate both from the same Lean.
- **Proofs, not just tests.** A proof covers every case (a refund never
  exceeds what was paid; a cluster never elects two leaders for one term).
  Tests cover the cases you thought of.
- **Arithmetic that means what it says.** In Lean, numbers never overflow,
  `3 - 5` on naturals is `0`, and dividing by zero gives zero. Every
  mainstream language differs somewhere, so a small runtime ships with the
  generated code to agree with Lean exactly.
- **Code you can review.** The output keeps your names and passes each
  language's strictest checker (tsc strict, pyright strict, clippy, javac
  with warnings as errors, staticcheck, `ruby -w`).
- **Find the bug before the proof.** Tag a state machine `@[leanto_explore]`
  and `leanto explore` tries every run within small bounds, printing the
  shortest one that breaks a property
  ([guide](docs/guide.md#exploring-your-own-state-machines)).
- **A good fit for AI-written code.** An agent writes the Lean and proofs; a
  person reviews the short statements of what is proved. Lean that leanto
  can't translate fails with a clear message at the line to change.

[The demo site](https://jordw.github.io/leanto/) runs code leanto generated,
unchanged, in your browser: a billing portal, a Raft cluster and a
feature-flag rollout, each listing what has been proved about it
(source in [`demo/`](demo/)).

## Using it in your own project

The [quick start](#quick-start) sets this up. Your Lean code lives in a small
Lean project in your repository, next to the app that uses it:

1. Create the Lean project, pinned to Lean v4.36.0, and add leanto as a
   dependency.
2. Write your rules and proofs, and mark the types and functions your app
   calls with `@[leanto]` (`@[leanto private]` checks a helper in your
   editor without making it public).
3. Run `leanto gen` for each language your app uses, through Lake or with the
   standalone binary from a
   [release](https://github.com/jordw/leanto/releases), and commit the
   generated code.
4. In CI, regenerate and fail if anything changed, so it never goes stale.

Each language's runtime is a small file written next to the generated code.
For apps with several generated trees, `leanto gen --runtime package` imports
it installed instead ([guide](docs/guide.md#install-the-runtime)):

| Language | Install the runtime (leanto 0.6.0 forms) |
|---|---|
| TypeScript | `npm install --save-exact https://github.com/jordw/leanto/releases/download/v0.6.0/leanto-runtime-0.6.0.tgz` |
| Go | `go get github.com/jordw/leanto/runtime/go@v0.6.0` |
| Rust | `leanto-rt = { git = "https://github.com/jordw/leanto", tag = "v0.6.0" }` (written into the generated `Cargo.toml`) |
| Python (3.12+) | `pip install "leanto-runtime @ git+https://github.com/jordw/leanto@v0.6.0#subdirectory=runtime/py"` |
| Ruby | `gem "leanto-runtime", git: "https://github.com/jordw/leanto", tag: "v0.6.0", glob: "runtime/rb/*.gemspec"` |
| Java | `com.github.jordw:leanto:v0.6.0` from `https://jitpack.io` |

The runtime's version is always leanto's own, checked by the generated code.
The TypeScript runtime is also on npm as `@leanto/runtime`; crates.io, PyPI,
RubyGems and Maven Central are future work.

[docs/guide.md](docs/guide.md) walks through each step with the files to
copy, and [`apps/billing/`](apps/billing/) is a complete example: subscription
billing in Lean, with its proofs and the TypeScript and Ruby code that uses
it. Per-language notes: [TypeScript](docs/typescript.md), [Go](docs/go.md),
[Ruby](docs/ruby.md), [Python](docs/python.md), [Java](docs/java.md).

To try the examples you need only Docker; Lean and all six languages with
their checkers run in a container:

```sh
git clone https://github.com/jordw/leanto.git && cd leanto
bin/dev --dev lake build                            # build leanto and its examples
bin/dev --dev lake exe leanto gen Examples.Cart --to ts --out ../out/ts
bin/dev --dev lake exe leanto gen Examples.Cart --to rb --out ../out/rb
bin/test                                            # run every check in every language
```

## How we know the generated code is right

Proofs cover the Lean. leanto's job is to make sure translation adds no
bugs, and four kinds of checks run on every change:

- **Lean computes the answers.** For every example, Lean runs the code itself
  and records the results (420 simulated Paxos and Raft runs, 122 simulated
  billing customers, thousands of arithmetic edge cases). Every language has
  to reproduce each one exactly.
- **Real-world programs.** 170 programs from the
  [VERINA](https://github.com/sunblaze-ucb/verina) benchmark go through every
  language and are compared with Lean's own output. Every program that
  translates and runs gives Lean's results in all six languages
  ([corpus/REPORT.md](corpus/REPORT.md)).
- **Inputs deep enough to break things.** Recursion 20,000 levels deep
  (linear) and 100,000 (tree and mutual), numbers past 2⁶⁴, and strings of
  every UTF-8 width.
- **Strict checkers.** All generated code passes each language's strictest
  type checker and linter.

## What it can't do yet

- **`IO` and `partial` definitions**, on purpose: side effects belong in your
  app, and leanto proves nothing about a `partial` function. `Float`
  (IEEE-754 binary64) is supported, edge for edge; `Float32` is not, and
  `Float.pow` follows the host's `pow`, so it is not bit-identical across
  platforms.
- **Iterating a hash map in Lean's order**, which comes from Lean's hash
  table internals. Membership, insertion, set operations and so on work.
- **Types that depend on values**, other than `Fin n` and `Vector α n`.
- **Arrays the analysis can't prove unshared.** Maps update in place
  everywhere, and so do arrays when nothing else holds the old value,
  including a state record threaded through step functions. An array also
  captured by a closure, taken apart by a `match` or passed to a function
  that doesn't update it is copied on its next update, where Lean might
  still update it in place.

The full list, with workarounds, is in [docs/limitations.md](docs/limitations.md).

## How it works

```
your Lean ──▶ Lean checks it ──▶ leanto reads the checked definitions ──▶ small typed IR ──▶ six languages
```

leanto runs inside Lean. It reads your `@[leanto]` definitions from the
checked environment through Lean's public metaprogramming API (no compiler
internals), simplifies them into a small statement-based language of about
twenty constructs, and prints that in each target language. leanto is itself
written in Lean. The design is in [docs/design.md](docs/design.md); what we
learned along the way is in [docs/findings.md](docs/findings.md).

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

**What's next:** adapters between your database rows and the generated types,
checked against your schema, and closing the remaining gaps the benchmark
finds.

## Contributing

Contributions are welcome; see [CONTRIBUTING.md](CONTRIBUTING.md). The most
valuable bug report is generated code that gives a different answer from
Lean: please use the "Wrong output" issue template. Security issues:
[SECURITY.md](SECURITY.md).

## License

[MIT](LICENSE). The vendored VERINA benchmark keeps its own license
(Apache-2.0, see [corpus/README.md](corpus/README.md)).
