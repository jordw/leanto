<p align="center"><img src="docs/logo.svg" alt="leanto: a lean-to shelter with a campfire inside" width="140"></p>

# leanto

**Prove and model-check critical logic in Lean, with verified compilation to TypeScript, Rust, Go, Java, Python and Ruby.**

Write rules, protocols or workflows as pure functions in [Lean](https://lean-lang.org),
model-check them for subtle bugs, and prove what must always hold for every input.
leanto compiles them to standalone TypeScript, Rust, Go, Java, Python or Ruby, and
proves in Lean's kernel that the generated code returns what the Lean function returns.
Your application calls it like ordinary code. You need Lean to build, not to run.

[Get started](#get-started) · [Guide](docs/guide.md) · [Demos](https://jordw.github.io/leanto/) · [Changelog](CHANGELOG.md)

Try the generated code in your browser:
[disconnect a Raft leader](https://jordw.github.io/leanto/raft.html), [change a subscription
mid-month](https://jordw.github.io/leanto/billing.html) or [replay a bug the checker
found](https://jordw.github.io/leanto/verification.html).

## Example

[This function](Examples/SplitBill.lean) splits a bill between people. A test
checks a few inputs; the theorem proves the shares add up to the bill for any
amount and any positive number of people.

```lean
@[leanto] def split (cents people : Nat) : List Nat :=
  match people with
  | 0 => []
  | others + 1 =>
    let share := cents / people
    share :: split (cents - share) others

/-- The shares always add up to the bill. -/
theorem split_sum (cents others : Nat) :
    (split cents (others + 1)).sum = cents := by
  induction others generalizing cents with
  | zero => simp [split]
  | succ n ih =>
    rw [split, List.sum_cons, ih]
    exact Nat.add_sub_cancel' (Nat.div_le_self ..)
```

`@[leanto]` exports a function. `leanto gen` compiles it to the languages you
ask for ([calling it in each](#call-the-generated-code)):

```ts
split(10000n, 3n) // [3333n, 3333n, 3334n]
```

Recursion becomes a loop (no stack overflow on large inputs), numbers keep
arbitrary precision, and the generated wrapper rejects invalid arguments and
converts internal linked lists to native arrays. That conversion is proved too.

<details>
<summary>TypeScript</summary>

```ts
function List_reverse(as: rt.List<bigint>): rt.List<bigint> {
  return rt.listRevAppend(as, null);
}

function split_onto(cents: bigint, people: bigint, acc: rt.List<bigint>): rt.List<bigint> {
  while (true) {
    if (people === 0n) {
      return List_reverse(acc);
    }
    const share = rt.natDiv(cents, people);
    cents = rt.natSub(cents, share);
    people = rt.natSub(people, 1n);
    acc = { head: share, tail: acc };
  }
}

/** `split`, without the checks of its arguments. */
export function splitCore(cents: bigint, people: bigint): rt.List<bigint> {
  return split_onto(cents, people, null);
}

/** Split `cents` between `people`. Each pays an equal part of what is left. */
export function split(cents: bigint, people: bigint): readonly bigint[] {
  if (!rt.isNat(cents)) {
    return rt.refused("split: cents", "a bigint, not negative", cents);
  }
  if (!rt.isNat(people)) {
    return rt.refused("split: people", "a bigint, not negative", people);
  }
  return splitHost(cents, people);
}

function splitHost(x0: bigint, x1: bigint): readonly bigint[] {
  return rt.arrOfList(splitCore(x0, x1));
}
```

</details>

<details>
<summary>Python</summary>

```python
def _list_reverse(as2: rt.List[int]) -> rt.List[int]:
    return rt.reverse(as2)


def _split_onto(cents: int, people: int, acc: rt.List[int]) -> rt.List[int]:
    while True:
        if people == 0:
            return _list_reverse(acc)
        share = rt.nat_div(cents, people)
        cents = rt.nat_sub(cents, share)
        people = rt.nat_sub(people, 1)
        acc = (share, acc)


def _split_core(cents: int, people: int) -> rt.List[int]:
    return _split_onto(cents, people, None)


def split(cents: int, people: int) -> tuple[int, ...]:
    """Split `cents` between `people`. Each pays an equal part of what is left."""
    if (type(cents) is not int) or (cents < 0):
        raise rt.refused("split: cents", "an int, not negative", cents)
    if (type(people) is not int) or (people < 0):
        raise rt.refused("split: people", "an int, not negative", people)
    return _split_host(cents, people)


def _split_host(x0: int, x1: int) -> tuple[int, ...]:
    return rt.array(_split_core(x0, x1))
```

</details>

<details>
<summary>Ruby</summary>

```ruby
# Split `cents` between `people`. Each pays an equal part of what is left.
def unchecked_split(cents, people)
  return split_onto(cents, people, nil)
end

# Split `cents` between `people`. Each pays an equal part of what is left.
def split(cents, people)
  Rt.nat(cents, "cents")
  Rt.nat(people, "people")
  return split_host(cents, people)
end

private

def list_reverse(as)
  return Rt.reverse(as)
end

def split_onto(cents, people, acc)
  while true
    if people == 0
      return list_reverse(acc)
    end
    share = Rt.nat_div(cents, people)
    cents = Rt.nat_sub(cents, share)
    people = Rt.nat_sub(people, 1)
    acc = Rt::Cons.new(share, acc)
  end
end

def split_host(x0, x1)
  return Rt.array(unchecked_split(x0, x1))
end
```

</details>

<details>
<summary>Go</summary>

```go
func listReverse(as *rt.List[rt.Nat]) *rt.List[rt.Nat] {
	return rt.Reverse(as)
}

func splitOnto(cents rt.Nat, people rt.Nat, acc *rt.List[rt.Nat]) *rt.List[rt.Nat] {
	for {
		if people == rt.NatOf(0) {
			return listReverse(acc)
		}
		share := cents.Div(people)
		cents = cents.Sub(share)
		people = people.Sub(rt.NatOf(1))
		acc = rt.Cons(share, acc)
	}
}

// SplitCore is Split, on rt's lists.
func SplitCore(cents rt.Nat, people rt.Nat) *rt.List[rt.Nat] {
	return splitOnto(cents, people, nil)
}

// Split `cents` between `people`. Each pays an equal part of what is left.
func Split(cents rt.Nat, people rt.Nat) []rt.Nat {
	return splitHost(cents, people)
}

func splitHost(x0 rt.Nat, x1 rt.Nat) []rt.Nat {
	return rt.OfList(SplitCore(x0, x1))
}
```

</details>

<details>
<summary>Java</summary>

```java
private static Rt.List<BigInteger> listReverse(Rt.List<BigInteger> as) {
  return Rt.reverse(as);
}

private static Rt.List<BigInteger> splitOnto(BigInteger cents, BigInteger people, Rt.List<BigInteger> acc) {
  while (true) {
    if (people.signum() == 0) {
      return listReverse(acc);
    }
    BigInteger share = Rt.natDiv(cents, people);
    cents = Rt.natSub(cents, share);
    people = Rt.natSub(people, BigInteger.ONE);
    acc = new Rt.List<>(share, acc);
  }
}

/** Split `cents` between `people`. Each pays an equal part of what is left. */
public static List<BigInteger> split(BigInteger cents, BigInteger people) {
  if (Rt.badNat(cents)) {
    throw Rt.refused("split: cents", "a number, not negative", cents);
  }
  if (Rt.badNat(people)) {
    throw Rt.refused("split: people", "a number, not negative", people);
  }
  return splitHost(cents, people);
}

public static Rt.List<BigInteger> splitUnchecked(BigInteger cents, BigInteger people) {
  return splitOnto(cents, people, null);
}

private static Rt.Array<BigInteger> splitHost(BigInteger x0, BigInteger x1) {
  return Rt.array(splitUnchecked(x0, x1));
}
```

</details>

<details>
<summary>Rust</summary>

```rust
fn list_reverse(as_: rt::List<Nat>) -> rt::List<Nat> {
    rt::reverse(as_)
}

fn split_onto(mut cents: Nat, mut people: Nat, mut acc: rt::List<Nat>) -> rt::List<Nat> {
    loop {
        if people == 0 {
            return list_reverse(acc);
        }
        let share = (&cents) / (&people);
        cents = (&cents) - (&share);
        people = (&people) - 1;
        acc = rt::cons(share, acc);
    }
}

/// Split `cents` between `people`. Each pays an equal part of what is left.
pub fn split_core(cents: Nat, people: Nat) -> rt::List<Nat> {
    split_onto(cents, people, rt::List::new())
}

pub fn split(cents: Nat, people: Nat) -> Vec<Nat> {
    rt::into_vec(split_host(cents, people))
}

fn split_host(x0: Nat, x1: Nat) -> rt::Array<Nat> {
    rt::array(&split_core(x0, x1))
}
```

</details>

## Model checking

Some bugs only show up after many steps in the wrong order. In
[Paxos](Examples/Paxos.lean), nodes agree on one value over a network that can
delay, duplicate or drop messages:

```lean
def agreement (s : State) : Bool :=
  s.nodes.all fun a => s.nodes.all fun b =>
    match a.chosen, b.chosen with
    | some v, some w => v == w
    | _, _ => true
```

A proposer must adopt any value already accepted by an acceptor.
[This mutant](Examples/Model/PaxosMutant.lean) proposes its own value anyway.
`leanto check` exhaustively explores every event order within your bounds and
prints the shortest counterexample: 18 steps here (last nine shown, where `1.0`
is node 0's ballot and `1.1` is node 1's):

```text
deliver n1→n0 prepare 1.1
deliver n0→n1 promise 1.1 (accepted 1.0=v0)
deliver n1→n0 accepted 1.0
deliver n1→n1 prepare 1.1
deliver n1→n1 promise 1.1 (accepted 1.0=v0)
deliver n1→n0 accept 1.1 v1
deliver n0→n1 accepted 1.1
deliver n1→n1 accept 1.1 v1
deliver n1→n1 accepted 1.1
```

Node 1 learned twice that `v0` was accepted, proposed `v1` anyway, and split
consensus. The fixed version [passes the bounded check](Examples/PaxosTwoProposers.lean)
and has [a general proof](Proofs/Paxos.lean) for any number of nodes and
proposals, which assumes that nodes don't lose their state. Both cover the exact
function leanto compiles ([try it in your
browser](https://jordw.github.io/leanto/paxos.html); see [the
guide](docs/guide.md#state-machines)).

## Workflows

Generated code is pure and never performs I/O. Instead, a workflow returns the
next request for your application to run alongside the state to resume from, and
your application feeds the response back. Here [the refund
workflow](apps/refund/Refund/Workflow.lean) handles two provider failures:

```text
load payment pay_1
refund $25.00, key re_1      unavailable
wait 1 s
refund $25.00, key re_1      unavailable
wait 2 s
refund $25.00, key re_1      accepted
record the refund
email the customer
```

After a timeout you can't tell whether the refund went through, so retries keep
the same idempotency key. If no retry settles it, the outcome is `unsettled` and a
second workflow (`reconcile`) checks the provider later. [Proved](apps/refund/Specs/Refund.lean)
for every sequence of responses:

- every provider call uses the same payment, amount and idempotency key;
- at most three provider calls are made;
- "not refunded" is returned only if the provider declined every call or later
  confirmed no refund exists;
- "refunded" is returned only after the refund is recorded.

Preventing double refunds still relies on the provider honoring the key and your
host running requests faithfully, one refund per payment at a time (~100 lines
in [TypeScript](apps/refund/host/ts/refunds.ts),
[Python](apps/refund/host/py/refunds.py),
[Ruby](apps/refund/host/rb/refund_jobs.rb), [Go](apps/refund/host/go/refunds.go),
[Java](apps/refund/host/java/Refunds.java) and
[Rust](apps/refund/host/rs/src/lib.rs)).

## How it works

All six languages share one proved core pipeline instead of six separate
compilers. Because every target is proved against the same Lean semantics,
generated TypeScript, Rust, Go, Java, Python and Ruby agree on every edge case
(arbitrary-precision arithmetic, Euclidean division, division by zero,
code-point string order and sorted maps).

```text
                    ┌───────────────────────────┐
                    │    Your Lean functions    │  + verified loop & array-
                    └─────────────┬─────────────┘    boundary rewrites in Lean
                                  │  1. translate (proved per function)
                                  ▼
                    ┌───────────────────────────┐
                    │           Core            │  functional: calls, match,
                    │                           │  records, ~40 operations
                    └─────────────┬─────────────┘
                                  │  2. lower (proved once for all languages)
                                  ▼
                    ┌───────────────────────────┐
                    │   Shared imperative IR    │  statements, loops, shapes;
                    │                           │  parameterized by language
                    └─────────────┬─────────────┘
                                  │  3. one syntax tree per language,
                                  │     proved, then printed
     ┌──────────┬──────────┬──────┴───┬──────────┬──────────┐
     ▼          ▼          ▼          ▼          ▼          ▼
┌─────────┐┌─────────┐┌─────────┐┌─────────┐┌─────────┐┌─────────┐
│  .ts    ││  .py    ││  .rb    ││  .go    ││  .java  ││  .rs    │
│ + rt.ts ││ + rt.py ││ + rt.rb ││ + rt/   ││ + Rt    ││ + rt.rs │
└─────────┘└─────────┘└─────────┘└─────────┘└─────────┘└─────────┘
```

1. **Rewrite and translate to Core.** Before codegen, Lean rewrites eligible
   recursions into tail loops ([Loops.lean](Leanto/Frontend/Loops.lean)) and
   generates twin types that convert internal linked lists to native arrays
   ([HostTwin.lean](Leanto/Frontend/HostTwin.lean)), proving each rewrite equal
   to your code. The frontend then translates everything into
   [Core](Leanto/Core/Core.lean), a small first-order language of ~40
   operations, and synthesizes a kernel-checked proof per function that Core
   returns Lean's answer.
2. **Lower once for all six targets.** Core lowers to a single
   [shared imperative IR](Leanto/Verification/JS.lean) of statements, `while`
   loops and data shapes, parameterized over how a target represents numbers
   and operations. [One general proof](Leanto/Verification/ToJSProof.lean)
   covers every program and every target language at once.
3. **Build each language's syntax tree, and prove it.** Each backend builds the
   tree of the file, which calls native operators or a small shipped runtime
   (`rt`), and Lean's kernel checks that the tree means what the IR does. Python, Ruby and Java share one
   [parameterized language model](Leanto/Backend/Dyn/Model.lean); TypeScript,
   [Go](Leanto/Backend/Go/GoModel.lean) and
   [Rust](Leanto/Backend/Rust/RustModel.lean) have dedicated models for their
   own type and memory rules. Each runtime is such a tree too, proved against
   Core once per language.
4. **Print the tree.** A small printer per language writes the tree that was
   proved, with parentheses wherever an operand isn't closed by itself. Nothing
   in Lean reads the text. The printers are trusted, and
   [tested](tests/printer/) against each language's official parser.

Lean's kernel checks every function's proof on every `leanto gen`; if anything
cannot be translated or proved, nothing is written. `leanto verify` re-proves
from scratch and compares every file on disk to the byte; `--independent`
re-checks the proofs with two independent checkers shipped with Lean (`con-ron`
and `nanoda`). Negative tests check that [swapping `if`
branches](tests/fixtures/small/Reject.lean) and [changing one
thing in the tree](tests/fixtures/small/MutantsGo.lean) fail verification.

### What you still have to trust

- **Lean's kernel** (or `con-ron` and `nanoda` under `leanto verify --independent`).
- **Each language's semantic model** (~1,000 lines of Lean, e.g.
  [Go](Leanto/Backend/Go/GoModel.lean) and [its runtime](Leanto/Backend/Go/GoRt.lean)),
  validated by running random programs in the real compilers and comparing results.
- **Each language's printer**, which writes the proved tree as text: tested on
  every pair of operators, the edges of names, strings and numbers, and random
  trees, which the language's official parser has to read as the same tree.

Bugs in this boundary are possible: up to 0.11.1, a user type named `Pair` could
collide with Lean's built-in pair and emit wrong code despite passing proofs
(refused since 0.12; [changelog](CHANGELOG.md#0120---2026-12-25)). See
[the guide](docs/guide.md#what-is-trusted) for the full trust boundary.

## Examples

| Example | What is proved | Demo |
| --- | --- | --- |
| [Subscription billing](apps/billing/) | [Refunds never exceed what was paid, and part of a billing period never costs more than all of it](apps/billing/Specs/Billing.lean) | [Try it](https://jordw.github.io/leanto/billing.html) |
| [Refund workflow](apps/refund/) | [A refund that may have been made is never reported as not made](apps/refund/Specs/Refund.lean) | |
| [Consent for AI agents](Examples/Consent.lean) | [A model's claim that the user agreed never counts as consent](proposals/Consent.lean) (a proposed specification) | |
| [Feature flags](Examples/FeatureFlags.lean) | [Raising a rollout's percentage never takes the feature away from anyone](Specs/FeatureFlags.lean) | [Try it](https://jordw.github.io/leanto/flags.html) |
| [Money](Examples/Money.lean) | [Every formatted amount parses back to the same amount](Specs/Money.lean) | [Try it](https://jordw.github.io/leanto/money.html) |
| [Card numbers and IBANs](Examples/Validators.lean) | [Changing one digit of a valid card number makes it invalid](Specs/Validators.lean) | [Try it](https://jordw.github.io/leanto/validators.html) |
| [Semantic versions](Examples/Semver.lean) | [Comparing versions gives a consistent order](Specs/Semver.lean) | [Try it](https://jordw.github.io/leanto/semver.html) |
| [Replicated set](Examples/ORSet.lean) | [Replicas can merge in any order and get the same set](Specs/ORSet.lean) | [Try it](https://jordw.github.io/leanto/orset.html) |
| [Raft](Examples/Raft.lean) | [At most one leader is elected in a term, if nodes keep their term, vote and log when they restart](Specs/Raft.lean) | [Try it](https://jordw.github.io/leanto/raft.html) |
| [Paxos](Examples/Paxos.lean) | [No two nodes choose different values](Specs/Paxos.lean) | [Try it](https://jordw.github.io/leanto/paxos.html) |

## Supported Lean

leanto compiles pure functions (proofs can use all of Lean):

- **Types:** `Nat`, `Int`, fixed-width uints, `String`, `Char`, `Bool`, `List`,
  `Array`, `Option`, [`Leanto.Map` / `Leanto.Set`](Leanto/Core/Collections.lean), and
  user-defined structures and inductive types (including recursive ones).
- **Control flow:** `if`, `match`, recursion, folds and `for` loops.
- **Not supported:** `Float`, `while`, I/O, and polymorphic exported functions.

I/O, databases, auth and concurrency stay in your app. See
[the guide](docs/guide.md#write-the-rules) for the full list.

## Get started

From your application's root:

```sh
curl -sSfL https://raw.githubusercontent.com/jordw/leanto/v0.13.0/init.sh | sh
```

Or from a local checkout: `sh /path/to/leanto/init.sh --leanto-path /path/to/leanto`.

[init.sh](init.sh) creates a Lean project in `logic/`, adds check and gen
commands (`npm run logic:check` / `logic:gen` for TypeScript, `bin/logic` for
others), and adds coding-agent instructions ([guide](docs/guide.md#set-up-leanto-init)).

### Try it without a project

With Docker running, from a checkout of this repo:

```sh
bin/dev --dev lake build -q Examples.SplitBill leanto
bin/dev --dev lake env ../.lake/build/bin/leanto gen Examples.SplitBill --to ts --out ../.lake/readme/ts
```

Change `--to ts` to `py`, `rb`, `go`, `java` or `rs` (with a separate `--out`)
for another language.

## Specs and coding agents

Humans own `Specs/`; coding agents can write the implementation and proofs,
and Lean checks them. Spec changes still need human review, since a weaker spec
is just as provable.

- `leanto gen --proofs` prints each exported function's specs and proof status
  in the generated file.
- [`leanto schema diff`](docs/guide.md#models) fails if a guarantee is no longer
  proved or a public signature breaks callers.

## Languages

| | Needs | Tested with |
| --- | --- | --- |
| TypeScript | | TypeScript 5.9 (strict), Node 24 |
| Python | 3.12 or later | Python 3.12, mypy `--strict`, pyright |
| Ruby | | Ruby 3.4, with RBS signatures |
| Go | 1.24 or later | Go 1.27, `go vet` |
| Java | 21 or later | JDK 25, `-Xlint:all -Werror` |
| Rust | 1.88 or later; `num-bigint`, `num-integer`, `num-traits` | Rust 1.99, Clippy |

The runtime is emitted alongside the generated code, with no leanto package to install.

### Call the generated code

With `Examples.SplitBill` generated into `logic/`:

```ts
import { split } from "./logic/Examples/SplitBill.ts";
split(10000n, 3n)
```

```python
from logic.examples.split_bill import split
split(10000, 3)
```

```ruby
require_relative "logic/examples/split_bill"
Examples::SplitBill.split(10000, 3)
```

```go
import ("leanto.gen/examples/splitbill"; "leanto.gen/rt")
splitbill.Split(rt.NatOf(10000), rt.NatOf(3))
```

```java
import examples.SplitBill;
SplitBill.split(BigInteger.valueOf(10000), BigInteger.valueOf(3))
```

```rust
use split_bill::{examples::split_bill::split, rt::Nat};
split(Nat::from(10000), Nat::from(3))
```

| Language | `Nat` | `List Nat` |
| --- | --- | --- |
| TypeScript | `bigint` | `readonly bigint[]` |
| Python | `int` | `tuple[int, ...]` |
| Ruby | `Integer` | `Array` |
| Go | `rt.Nat` | `[]rt.Nat` |
| Java | `BigInteger` | `List<BigInteger>` |
| Rust | `Nat` or `&Nat` | `Vec<Nat>` |

- **Python:** import as a package; pass `tuple(xs)` (lists are refused).
- **Go:** `--module` sets the import path (default `leanto.gen`).
- **Rust:** read-only parameters are borrowed (`&T`), so check the signature.

See [the guide](docs/guide.md#call-the-generated-code) for the remaining types.

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). Report security issues as
[SECURITY.md](SECURITY.md) describes.

## License

[MIT](LICENSE)
