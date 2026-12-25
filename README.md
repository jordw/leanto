<p align="center"><img src="docs/logo.svg" alt="leanto: a lean-to shelter with a campfire inside" width="140"></p>

# leanto

**Prove the rules your app depends on.**

With leanto you write a rule as a function in [Lean](https://lean-lang.org),
say what must always be true of it, and prove it for every input. leanto turns
the function into TypeScript, Python, Ruby, Go, Java or Rust, and proves that
the generated code returns what the Lean function returns. Your application
calls it like any other code. You need Lean to build, not to run.

[Get started](#add-it-to-your-project) · [Guide](docs/guide.md) · [Demos](https://jordw.github.io/leanto/) · [Changelog](CHANGELOG.md)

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

### Adding up isn't enough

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

That the customer is refunded only once also depends on the provider, which has
to honor the key, and on your application, which has to carry out the requests
as given and take refunds of the same payment one at a time. The code that does
this is [about 70 lines of TypeScript](apps/refund/host/ts/refunds.ts), with
versions in [Python](apps/refund/host/py/refunds.py) and
[Ruby](apps/refund/host/rb/refund_jobs.rb).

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

## What you can write

Functions that take values and return values: arithmetic, strings, lists,
options, and your own structures and enums. Use recursion, a fold or a `for`
loop, and [`Leanto.Map` and `Leanto.Set`](Leanto/Core/Lib.lean) for
collections. A type can be made of itself, such as a rule made of rules or a
folder with a list of folders. There is no `Float`, and an exported function
can't be generic. [The guide](docs/guide.md#write-the-rules) has the rest of
the limits. They apply to the code you generate; your proofs can use all of
Lean.

I/O, concurrency and authentication stay in your application, with its tests.
leanto can prove that a refund never exceeds the balance it was given, but not
that two requests didn't read the same balance.

## Add it to your project

From your application's root:

```sh
curl -sSfL https://raw.githubusercontent.com/jordw/leanto/v0.12.0/init.sh | sh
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

### Or try it first

With Docker running, from a checkout of this repository:

```sh
bin/dev --dev lake build -q Examples.SplitBill leanto
bin/dev --dev lake env ../.lake/build/bin/leanto gen Examples.SplitBill --to ts --out ../.lake/readme/ts
```

The first command also builds the development image. The second writes
`.lake/readme/ts/Examples/SplitBill.ts`. For another language, change `--to` to
`py`, `rb`, `go`, `java` or `rs`, and `--out` to another directory.

## Who writes what

The specifications say what your application promises, so a person should own
them. They are short, and separate from the code and the proofs. `leanto gen`
with `--proofs` lists them above each generated function and says whether they
are proved.

Proofs are more work to write than to check, because Lean does the checking.
That makes them a reasonable job for a coding agent. The instructions that
`init.sh` adds tell agents to write new specifications as proposals, to change
approved ones only if you say so, and to take expected test values from Lean.
[`leanto schema diff`](docs/guide.md#models)
compares two versions of a model's interface, and fails if a guarantee is no
longer proved or a change would break the code that calls it. But nothing stops
an agent from weakening a specification and proving the weaker one, so review
changes to specifications yourself.

## Languages

| | Needs | Tested with |
| --- | --- | --- |
| TypeScript | | TypeScript 5.9 (strict), Node 24 |
| Python | 3.12 or later | Python 3.12, mypy `--strict`, pyright |
| Ruby | | Ruby 3.4, with RBS signatures |
| Go | 1.24 or later | Go 1.27, `go vet` |
| Java | 21 or later | JDK 25, `-Xlint:all -Werror` |
| Rust | edition 2024; `num-bigint`, `num-integer`, `num-traits` | Rust 1.99, Clippy |

The runtime that generated code calls is written next to it, so there is no
leanto package to install.

## What if leanto has a bug?

For every exported function, `leanto gen` builds a proof that the code in the
file computes the same result as the Lean function, and Lean's kernel checks
it. If any function can't be translated or proved, gen says where and why, and
writes nothing. A bug in the translation then gives you an error, not wrong
code, unless it is in one of the parts that you still have to trust.

**How the proof is possible.** Proving things about all of Go or Python would
be impractical, but leanto only writes a small part of each language. Your
function is first translated into a small language of calls, branches, loops,
records, lists, and about 40 operations on numbers, strings and arrays. In each
target language an operation is either built in or a function in the runtime
that gen writes next to your code, and it is proved, once per language, to give
Lean's answer. That leaves two proofs for your function: that the small program
computes what the Lean does, and that the text of the file is that program. For
the second, gen reads back the text that it is about to write.

**Check it again.** `leanto verify` makes the proofs again and compares every
generated file with what was proved, to the byte. With `--independent`, two
other proof checkers, con-ron and nanoda, which share no code with Lean's
kernel, have to accept them too.

**How we test that.** We make mistakes on purpose.
[One test](tests/fixtures/small/Reject.lean) swaps the two branches of an `if`
in the translated program, and the proof has to fail.
[Others](tests/fixtures/small/MutantsGo.lean) change one word at a time in the
generated text, and the change has to be refused.

**What you still trust.** Lean's kernel, the program that reads the text back,
and a description, about a thousand lines of Lean per language, of what the
generated code means when it runs. We test the descriptions by running random
programs in the real language and comparing the results with Lean's. This can
fail: up to 0.11.1, a type of your own named `Pair` could be mistaken for Lean's
built-in pair, and the generated code gave wrong answers with its proofs
checked. 0.12.0 [refuses it](CHANGELOG.md#0120---2026-12-25). The guide lists
[everything you have to trust](docs/guide.md#what-is-trusted).

If generated code ever gives a different answer from Lean, please report it
with the "Wrong output" issue template.

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). Report security issues as
[SECURITY.md](SECURITY.md) describes.

## License

[MIT](LICENSE)
