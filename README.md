<p align="center"><img src="docs/logo.svg" alt="leanto: a lean-to shelter with a campfire inside" width="140"></p>

# leanto

leanto compiles functions written in [Lean](https://lean-lang.org) to
TypeScript, Python, Ruby, Go, Java and Rust, and proves that the generated
code returns what the Lean function returns.

It is for small pieces of logic that are expensive to get wrong: how much to
refund, how to split a bill, who can approve a transfer. You write the
function in Lean, prove what you need to know about it, and call the generated
code from your application. You need Lean to build, not to run.

[Guide](docs/guide.md) · [Demos](https://jordw.github.io/leanto/) · [Changelog](CHANGELOG.md)

## Example

[This function](Examples/SplitBill.lean) splits a bill between people.
The theorem says that the shares add up to the bill, for any amount and any
number of people above zero.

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
languages you ask for:

<details open>
<summary>TypeScript</summary>

```ts
/** `split`, without the checks of its arguments. */
export function splitCore(cents: bigint, people: bigint): rt.List<bigint> {
  if (people === 0n) {
    return null;
  }
  const share = rt.natDiv(cents, people);
  return { head: share, tail: splitCore(rt.natSub(cents, share), rt.natSub(people, 1n)) };
}

/**
 * Split `cents` between `people`. Each pays an equal part of what is left.
 *
 * Not a loop: `split` calls itself as deep as its `people` makes it.
 * Limit what a user can pass: a stack overflow is an error.
 */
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
def _split_core(cents: int, people: int) -> rt.List[int]:
    if people == 0:
        return None
    share = rt.nat_div(cents, people)
    return (share, _split_core(rt.nat_sub(cents, share), rt.nat_sub(people, 1)))


def split(cents: int, people: int) -> tuple[int, ...]:
    """Split `cents` between `people`. Each pays an equal part of what is left.

    Not a loop: `split` calls itself as deep as its `people` makes it.
    Limit what a user can pass: a stack overflow is an error.
    """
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
#
# Not a loop: `split` calls itself as deep as its `people` makes it.
# Limit what a user can pass: a stack overflow is an error.
def unchecked_split(cents, people)
  return nil if people == 0

  share = Rt.nat_div(cents, people)
  Rt::Cons.new(share, unchecked_split(Rt.nat_sub(cents, share), Rt.nat_sub(people, 1)))
end

# Split `cents` between `people`. Each pays an equal part of what is left.
#
# Not a loop: `split` calls itself as deep as its `people` makes it.
# Limit what a user can pass: a stack overflow is an error.
def split(cents, people)
  Rt.nat(cents, "cents")
  Rt.nat(people, "people")
  split_host(cents, people)
end

private

def split_host(x0, x1) = Rt.array(unchecked_split(x0, x1))
```

</details>

<details>
<summary>Go</summary>

```go
// SplitCore is Split, on rt's lists.
func SplitCore(cents rt.Nat, people rt.Nat) *rt.List[rt.Nat] {
	if people == rt.NatOf(0) {
		return nil
	}
	share := cents.Div(people)
	return rt.Cons(share, SplitCore(cents.Sub(share), people.Sub(rt.NatOf(1))))
}

// Split `cents` between `people`. Each pays an equal part of what is left.
//
// Not a loop: `split` calls itself as deep as its `people` makes it.
// Limit what a user can pass: a stack overflow ends the process.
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
/**
 * Split `cents` between `people`. Each pays an equal part of what is left.
 *
 * Not a loop: `split` calls itself as deep as its `people` makes it.
 * Limit what a user can pass: a stack overflow is an error.
 */
public static List<BigInteger> split(BigInteger cents, BigInteger people) {
  if (Rt.badNat(cents)) throw Rt.refused("split: cents", "a number, not negative", cents);
  if (Rt.badNat(people)) throw Rt.refused("split: people", "a number, not negative", people);
  return splitHost(cents, people);
}

public static Rt.List<BigInteger> splitUnchecked(BigInteger cents, BigInteger people) {
  if (people.signum() == 0) {
    return null;
  }
  BigInteger share = Rt.natDiv(cents, people);
  return new Rt.List<>(share, splitUnchecked(Rt.natSub(cents, share), Rt.natSub(people, BigInteger.ONE)));
}

private static Rt.Array<BigInteger> splitHost(BigInteger x0, BigInteger x1) {
  return Rt.array(splitUnchecked(x0, x1));
}
```

</details>

<details>
<summary>Rust</summary>

```rust
/// Split `cents` between `people`. Each pays an equal part of what is left.
///
/// Not a loop: `split` calls itself as deep as its `people` makes it.
/// Limit what a user can pass: a stack overflow ends the process.
pub fn split_core(cents: &Nat, people: &Nat) -> rt::List<Nat> {
    if *people == 0 {
        return rt::List::new();
    }
    let share = cents / people;
    rt::cons(share.clone(), split_core(&(cents - &share), &(people - 1)))
}

pub fn split(cents: &Nat, people: &Nat) -> Vec<Nat> {
    rt::into_vec(split_host(cents, people))
}

fn split_host(x0: &Nat, x1: &Nat) -> rt::Array<Nat> {
    rt::array(&split_core(x0, x1))
}
```

</details>

Numbers have arbitrary precision, as they do in Lean. The function works on a
linked list inside and returns an ordinary array or list; that conversion is
proved too.

## What is proved

For every exported function, `leanto gen` builds a proof that the code in the
file computes the same result as the Lean function, and Lean's kernel checks
it. If any function can't be translated or proved, gen says where and why, and
writes nothing.

None of this says that your function does what you wanted. For that you state
properties and prove them, like `split_sum` above. If you pass your
specifications and proofs to gen with `--proofs`, the comment above each
generated function lists what has been proved about it.

## How it can be proved

Proving things about all of Go or Python would be impractical. leanto doesn't have
to, because it only ever writes a small part of each language.

Your function is first translated into a small intermediate language: calls,
branches, loops, records, lists, and about 40 operations on numbers, strings and
arrays. All six languages share it. In each of them an operation is either a
built-in operator or a function in the runtime that gen writes next to your
code, and it is proved, once per language, to give the answer Lean gives. For
the runtime, that proof is about the file gen writes, not about a copy of it.

That leaves two things to prove about your function: that the intermediate
program computes what the Lean function does, and that the text of the file is
that program.

What you trust is a description, about a thousand lines of Lean per language, of
what the code leanto writes, and its runtime, mean when they run. We test it by running
random programs in the real language and comparing the results with Lean's. The
guide lists [everything you have to trust](docs/guide.md#what-is-trusted).

## What you can compile

Functions that take values and return values: arithmetic, strings, lists,
options, and your own structures and enums. Use recursion or a fold instead of
a `for` loop, and [`Leanto.Map` and `Leanto.Set`](Leanto/Core/Lib.lean) for
collections. A type can have fields of its own type, such as a rule made of
rules; one with a list of itself isn't supported yet.

I/O, concurrency and authentication stay in your application, with its tests.
leanto can prove that a refund never exceeds the balance it was given, but not
that two requests didn't read the same balance.

[Billing](apps/billing/) and [refunds](apps/refund/) are complete examples, and
[Paxos](Examples/Paxos.lean) is a larger one.

## Try it

With Docker running, from a checkout of this repository:

```sh
bin/dev --dev lake build -q Examples.SplitBill leanto
bin/dev --dev lake env ../.lake/build/bin/leanto gen Examples.SplitBill --to ts --out ../.lake/readme/ts
```

The first command also builds the development image. The second writes
`.lake/readme/ts/Examples/SplitBill.ts`. For another language, change `--to` to
`py`, `rb`, `go`, `java` or `rs`, and `--out` to another directory.

## Add it to your project

From your application's root:

```sh
curl -sSfL https://raw.githubusercontent.com/jordw/leanto/v0.11.0/init.sh | sh
```

or, from a local checkout of leanto:

```sh
sh /path/to/leanto/init.sh --leanto-path /path/to/leanto
```

[The script](init.sh) creates a Lean project in `logic/` and adds commands to
check the proofs and generate the code: `npm run logic:check` and
`npm run logic:gen` in a TypeScript project, `bin/logic check` and
`bin/logic gen` in others. It also adds instructions for coding agents. The
generated code needs no package. [The guide](docs/guide.md#set-up-leanto-init)
has the details.

## Checking state machines

Some bugs only show up after several steps. If you describe your logic as a
state machine, `leanto check` tries every sequence of the inputs you list and
prints the shortest one that breaks a rule. Here each request uses two credits
and the limit is five:

```text
  Initial state  "0"
  Input "add2"   "2"
  Input "add2"   "4"
  Input "add2"   "6"  ← invariant violated
```

The step function it checks can be the one you compile. Unlike a proof, a check
covers only the inputs and bounds you give it.
[The guide](docs/guide.md#state-machines) explains how to write a machine.

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). If generated code ever gives a different
answer from Lean, please report it with the "Wrong output" issue template.
Report security issues as [SECURITY.md](SECURITY.md) describes.

## License

[MIT](LICENSE)
