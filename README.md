<p align="center"><img src="docs/logo.svg" alt="leanto: a lean-to shelter with a campfire inside" width="140"></p>

# leanto

**Prove the rules your app depends on.**

With leanto you write a rule as a function in [Lean](https://lean-lang.org),
say what must always be true of it, and prove it for every input. leanto turns
the function into TypeScript, Python, Ruby, Go, Java or Rust, and proves that
the generated code returns what the Lean function returns. Your application
calls it like any other code. You need Lean to build, not to run.

[Get started](#get-started) · [Guide](docs/guide.md) · [Demos](https://jordw.github.io/leanto/) · [Changelog](CHANGELOG.md)

To see generated code run without installing anything, try the demos:
[disconnect a Raft leader](https://jordw.github.io/leanto/raft.html), [change a subscription
mid-month](https://jordw.github.io/leanto/billing.html) or [replay a bug that the checker
found](https://jordw.github.io/leanto/verification.html).

## Example

[This function](Examples/SplitBill.lean) splits a bill between people. A test
would try a few bills. The theorem says that the shares add up to the bill for
any amount and any number of people above zero.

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

`@[leanto]` marks a function to export. `leanto gen` writes it in the
languages you ask for, and your application calls `split`:

```ts
split(10000n, 3n) // [3333n, 3333n, 3334n]
```

[Calling it from the other languages](#call-the-generated-code) is much the same.

The rest of the file is what makes that work. The recursion became a loop, so a
large number of people doesn't overflow the stack, and `split` refuses
arguments that aren't whole numbers from zero up.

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
    if type(cents) is not int or cents < 0:
        raise rt.refused("split: cents", "an int, not negative", cents)
    if type(people) is not int or people < 0:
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
def unchecked_split(cents, people) = split_onto(cents, people, nil)

# Split `cents` between `people`. Each pays an equal part of what is left.
def split(cents, people)
  Rt.nat(cents, "cents")
  Rt.nat(people, "people")
  split_host(cents, people)
end

private

def list_reverse(as) = Rt.reverse(as)

def split_onto(cents, people, acc)
  while true
    return list_reverse(acc) if people == 0
    share = Rt.nat_div(cents, people)
    cents = Rt.nat_sub(cents, share)
    people = Rt.nat_sub(people, 1)
    acc = Rt::Cons.new(share, acc)
  end
end

def split_host(x0, x1) = Rt.array(unchecked_split(x0, x1))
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
  if (Rt.badNat(cents)) throw Rt.refused("split: cents", "a number, not negative", cents);
  if (Rt.badNat(people)) throw Rt.refused("split: people", "a number, not negative", people);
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
        let share = &cents / &people;
        cents = &cents - &share;
        people = &people - 1;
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

Numbers have arbitrary precision, as they do in Lean. The function works on a
linked list inside and returns an ordinary array or list; that conversion is
proved too.

### A proof covers only what you state

Charge one person the whole $100 and the others nothing, and the shares still
add up. `split_sum` is true of that function too, so it can't be all that you
ask for. A second theorem says that the split is fair:

```lean
/-- No two shares differ by more than a cent. -/
theorem split_even (cents people : Nat) :
    ∀ a ∈ split cents people, ∀ b ∈ split cents people, a ≤ b + 1
```

[Bill.lean](demo/Bill.lean) has its proof, and the unfair split that passes the
first theorem. A proof covers what the theorem says and nothing else, so the
theorems are what to review most carefully.

## Model checking

Some bugs need many steps in the wrong order. In
[Paxos](Examples/Paxos.lean), nodes agree on one value by exchanging messages
that can arrive late, twice or never. The rule is that no two nodes choose
different values:

```lean
def agreement (s : State) : Bool :=
  s.nodes.all fun a => s.nodes.all fun b =>
    match a.chosen, b.chosen with
    | some v, some w => v == w
    | _, _ => true
```

A node that proposes a value has to ask the others first, and take over a value
that one of them has already accepted.
[This version](Examples/Model/PaxosMutant.lean) has a classic bug: it proposes
its own value anyway. `leanto check` tries every order of events within the
bounds you give it, here two nodes that each propose once and never time out,
and prints the shortest run that breaks the rule. It takes 18 steps. These are
the last nine, where `1.0` is node 0's ballot and `1.1` is node 1's:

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

Node 1 was told twice that `v0` had been accepted, and proposed `v1`. Node 0 has
chosen `v0`, and node 1 now chooses `v1`.

The correct version [passes the same check](Examples/PaxosTwoProposers.lean).
That covers two nodes and one proposal each, and nothing larger. For any number
of nodes and proposals there is [a proof](Proofs/Paxos.lean), which assumes that
nodes don't lose their state. A check is quick to set up and shows you the bug;
a proof covers every case. Both are about the function that leanto compiles,
which you can [run in your browser](https://jordw.github.io/leanto/paxos.html).
[The guide](docs/guide.md#state-machines) explains how to write a machine.

## Workflows

A workflow is a state machine that asks your application to do things. A refund
has to read a database, call a payment provider and send an email. Generated
code does none of that itself. [The refund
workflow](apps/refund/Refund/Workflow.lean) returns the next request for your
application to carry out, with the state to go on from, and your application
passes the answer back. Here the provider fails twice:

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

After a timeout you can't tell whether the refund went through, so a retry has
to be safe. [Two things are proved](apps/refund/Specs/Refund.lean), whatever the
services answer and in whatever order:

- every call to the provider has the same payment, amount and idempotency key;
- there are at most three calls.

If no answer arrives, the refund may have been made all the same. The outcome
is then `unsettled`, not "failed", and a second workflow, `reconcile`, asks the
provider later what became of it. [A proposed
specification](apps/refund/proposals/Settled.lean), proved too, says that the
customer is told "not refunded" only if the provider declined every call, or
answered later that it has no such refund.

That the customer is refunded only once also depends on the provider, which has
to honor the key, and on your application, which has to carry out the requests
as given, take refunds of the same payment one at a time, and reconcile only
when no call can still be under way. The code that does this is [about 100 lines
of TypeScript](apps/refund/host/ts/refunds.ts), with versions in
[Python](apps/refund/host/py/refunds.py),
[Ruby](apps/refund/host/rb/refund_jobs.rb), [Go](apps/refund/host/go/refunds.go),
[Java](apps/refund/host/java/Refunds.java) and
[Rust](apps/refund/host/rs/src/lib.rs).

## How it works

```text
                    ┌───────────────────────────┐
                    │    Your Lean functions    │
                    └─────────────┬─────────────┘
                                  │  1. translate
                                  ▼
                    ┌───────────────────────────┐
                    │           Core            │  functional: calls, match,
                    │                           │  records, ~40 operations
                    └─────────────┬─────────────┘
                                  │  2. lower
                                  ▼
                    ┌───────────────────────────┐
                    │        Shared tree        │  imperative: statements,
                    │                           │  loops, objects
                    └─────────────┬─────────────┘
                                  │  3. print
     ┌──────────┬──────────┬──────┴───┬──────────┬──────────┐
     ▼          ▼          ▼          ▼          ▼          ▼
┌─────────┐┌─────────┐┌─────────┐┌─────────┐┌─────────┐┌─────────┐
│  .ts    ││  .py    ││  .rb    ││  .go    ││  .java  ││  .rs    │
│ + rt.ts ││ + rt.py ││ + rt.rb ││ + rt/   ││ + Rt    ││ + rt.rs │
└─────────┘└─────────┘└─────────┘└─────────┘└─────────┘└─────────┘
                                  │  4. read back and compare
                                  ▼
                    ┌───────────────────────────┐
                    │   Model of the language   │  what the code and its
                    │     (in Lean, one each)   │  runtime do when they run
                    └───────────────────────────┘
```

1. **Translate.** Each function, and everything it calls, becomes
   [Core](Leanto/Core/Core.lean), a small language with no loops and no
   assignment. *Proved for each function:* Core gives Lean's answer.
2. **Lower.** Core becomes [a tree of statements](Leanto/Verification/JS.lean)
   that all six languages share. Recursion turns into loops here, where it can.
   *Proved once, for every program:* the tree gives Core's answer.
3. **Print.** Each language writes the tree in its own syntax. An operation of
   Core becomes something the language has built in, or a call of the runtime
   (`rt`) that gen writes next to your code. *Proved once for each language:*
   each operation gives Lean's answer, and so does the language's own form of
   the tree.
4. **Read back.** gen parses the text it is about to write, and compares it with
   the tree it should be. *Proved for each function,* so a bug in the printer is
   an error, not wrong code.

**The models.** Lean can't run Go or Python, so each language has a model: a
description in Lean of what the parts of it that leanto uses do.
[Go's](Leanto/Backend/Go/GoModel.lean), for example, says what its statements,
structs and integers do. The runtime is proved from its own source files, against
[a model](Leanto/Backend/Go/GoRt.lean) of what it uses.

Together these give one theorem for each exported function: in the model of the
language, the function in the file returns what the Lean function returns. That
the real language does what its model says is tested, not proved.

## Examples

| Example | What is proved | Demo |
| --- | --- | --- |
| [Subscription billing](apps/billing/) | [Refunds never exceed what was paid, and part of a billing period never costs more than all of it](apps/billing/Specs/Billing.lean) | [Try it](https://jordw.github.io/leanto/billing.html) |
| [Refund workflow](apps/refund/) | [Retries repeat the same request, at most three times](apps/refund/Specs/Refund.lean) | |
| [Consent for AI agents](Examples/Consent.lean) | [A model's claim that the user agreed never counts as consent](proposals/Consent.lean) (a proposed specification) | |
| [Feature flags](Examples/FeatureFlags.lean) | [Raising a rollout's percentage never takes the feature away from anyone](Specs/FeatureFlags.lean) | [Try it](https://jordw.github.io/leanto/flags.html) |
| [Money](Examples/Money.lean) | [Every formatted amount parses back to the same amount](Specs/Money.lean) | [Try it](https://jordw.github.io/leanto/money.html) |
| [Card numbers and IBANs](Examples/Validators.lean) | [Changing one digit of a valid card number makes it invalid](Specs/Validators.lean) | [Try it](https://jordw.github.io/leanto/validators.html) |
| [Semantic versions](Examples/Semver.lean) | [Comparing versions gives a consistent order](Specs/Semver.lean) | [Try it](https://jordw.github.io/leanto/semver.html) |
| [Replicated set](Examples/ORSet.lean) | [Replicas can merge in any order and get the same set](Specs/ORSet.lean) | [Try it](https://jordw.github.io/leanto/orset.html) |
| [Raft](Examples/Raft.lean) | [At most one leader is elected in a term, if nodes keep their term, vote and log when they restart](Specs/Raft.lean) | [Try it](https://jordw.github.io/leanto/raft.html) |
| [Paxos](Examples/Paxos.lean) | [No two nodes choose different values](Specs/Paxos.lean) | [Try it](https://jordw.github.io/leanto/paxos.html) |

## Supported Lean

leanto compiles pure functions: they take values and return values.

- **Types:** whole numbers, strings, lists, options, and your own structures and
  enums, including recursive ones. [`Leanto.Map` and
  `Leanto.Set`](Leanto/Core/Lib.lean) for collections.
- **Control flow:** `if`, `match`, recursion, folds and `for` loops.
- **Not supported:** `Float`, `while`, I/O, and generic exported functions.

The database, the network, concurrency and authentication stay in your
application. leanto can prove that a refund never exceeds the balance it was
given, but not that two requests didn't read the same balance.

These limits don't apply to your proofs, which can use all of Lean.
[The guide](docs/guide.md#write-the-rules) has the full list.

## Get started

From your application's root:

```sh
curl -sSfL https://raw.githubusercontent.com/jordw/leanto/v0.12.6/init.sh | sh
```

or, from a local checkout of leanto:

```sh
sh /path/to/leanto/init.sh --leanto-path /path/to/leanto
```

[The script](init.sh) creates a Lean project in `logic/` and adds commands to
check the proofs and generate the code: `npm run logic:check` and
`npm run logic:gen` in a TypeScript project, `bin/logic check` and
`bin/logic gen` in others. It also adds instructions for coding agents.
[The guide](docs/guide.md#set-up-leanto-init) has the details.

### Try it without a project

With Docker running, from a checkout of this repository:

```sh
bin/dev --dev lake build -q Examples.SplitBill leanto
bin/dev --dev lake env ../.lake/build/bin/leanto gen Examples.SplitBill --to ts --out ../.lake/readme/ts
```

The first command also builds the development image. The second writes
`.lake/readme/ts/Examples/SplitBill.ts`. For another language, change `--to` to
`py`, `rb`, `go`, `java` or `rs`, and `--out` to another directory.

## Specs and coding agents

A spec is a statement about your code that has to be proved, like `split_sum`
above. A person should decide what the specs say. A coding agent can write the
code and the proofs, because Lean checks every proof.

`init.sh` sets this up. Its instructions tell agents to propose new specs, to
change approved ones only if you say so, and to take expected test values from
Lean. Review every change to a spec yourself: an agent can still weaken one and
prove the weaker version.

- `leanto gen --proofs` lists the specs above each generated function, and
  whether they are proved.
- [`leanto schema diff`](docs/guide.md#models) fails if a guarantee is no longer
  proved, or if a change would break the code that calls yours.

## Languages

| | Needs | Tested with |
| --- | --- | --- |
| TypeScript | | TypeScript 5.9 (strict), Node 24 |
| Python | 3.12 or later | Python 3.12, mypy `--strict`, pyright |
| Ruby | | Ruby 3.4, with RBS signatures |
| Go | 1.24 or later | Go 1.27, `go vet` |
| Java | 21 or later | JDK 25, `-Xlint:all -Werror` |
| Rust | 1.88 or later; `num-bigint`, `num-integer`, `num-traits` | Rust 1.99, Clippy |

The runtime that generated code calls is written next to it, so there is no
leanto package to install.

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

Whole numbers have no upper limit, so some languages need their own type for them:

| | `Nat` | `List Nat` |
| --- | --- | --- |
| TypeScript | `bigint` | `readonly bigint[]` |
| Python | `int` | `tuple[int, ...]` |
| Ruby | `Integer` | `Array` |
| Go | `rt.Nat` | `[]rt.Nat` |
| Java | `BigInteger` | `List<BigInteger>` |
| Rust | `Nat` or `&Nat` | `Vec<Nat>` |

- **Python:** import the code as a package. A list is refused: pass `tuple(xs)`.
- **Go:** `--module` sets the import path, which is `leanto.gen` otherwise.
- **Rust:** a function borrows what it only reads, so check its signature.

[The guide](docs/guide.md#call-the-generated-code) has the other types.

## How it is verified

Lean's kernel checks the proof of every function each time you run `leanto gen`.
If a function can't be translated or proved, you get an error and no files.

`leanto verify` proves everything again and compares the files with the result.
With `--independent`, two more proof checkers have to agree, con-ron and nanoda,
which share no code with Lean's kernel.

We also break things on purpose. [One test](tests/fixtures/small/Reject.lean)
swaps the branches of an `if`, and the proof has to fail.
[Others](tests/fixtures/small/MutantsGo.lean) change one word at a time in the
generated text, and the change has to be refused.

### What you still have to trust

- Lean's kernel.
- The model of each language, about a thousand lines of Lean. We test it by
  running random programs in the real language and comparing the results.
- The parser that reads the generated text back. We compare it with the
  language's own.

This can go wrong. Up to 0.11.1, a type of your own named `Pair` could be
mistaken for Lean's built-in pair, and the generated code gave wrong answers with
its proofs checked. Since 0.12 leanto [refuses it](CHANGELOG.md#0120---2026-12-25).

The guide has [the full list](docs/guide.md#what-is-trusted). If generated code
ever gives a different answer from Lean, please report it with the "Wrong output"
issue template.

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). Report security issues as
[SECURITY.md](SECURITY.md) describes.

## License

[MIT](LICENSE)
