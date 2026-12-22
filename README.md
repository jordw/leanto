<p align="center"><img src="docs/logo.svg" alt="leanto: a lean-to shelter with a campfire inside" width="140"></p>

# leanto

**Write a rule once in [Lean](https://lean-lang.org), verify it, and call
it from TypeScript, Rust, Python, Ruby, Java or Go.** Lean is only needed
at build time.

Start with a decision where a mistake is expensive. Can this customer get
a refund? Can this account approve a transfer? Should this user see a new
feature?

An agent can write the Lean code, specifications and proofs. You review
the rules and their assumptions. When the implementation changes, Lean
checks the proofs again.

- [Review the rules in English](#review-the-rules-in-english) to see exactly which cases a specification covers.
- [Check sequences of events](#check-sequences-of-events) to find a concrete way a rule can fail.
- [Compile the verified logic](#compile-the-verified-logic) into a module your application imports.

[Live demos](https://jordw.github.io/leanto/) · [Quick start](#quick-start) · [Use it in your project](#using-it-in-your-own-project) · [Guide](docs/guide.md)

## Review the rules in English

Suppose an agent changes how you roll out a feature. You want to know
whether raising the rollout percentage can take the feature away from
someone who already has it.

`leanto review` reads the [Lean specifications](Specs/FeatureFlags.lean)
and shows each rule alongside its proof status. Here are two excerpts
from the rollout example.

```text
Examples.FeatureFlags.Spec.nobodyAtZero
  proof: proved; rendering: complete
  For every flag and userId (strings), inRollout(flag, userId, 0) is false.

Examples.FeatureFlags.Spec.monotone
  proof: proved; rendering: complete
  For every flag and userId (strings), and p and q (non-negative integers),
  if p is at most q and inRollout(flag, userId, p) is true,
  then inRollout(flag, userId, q) is true.
```

The second rule gives you the guarantee you asked for. It still allows
the agent to change the hash function and move users between buckets.
If assignments must survive an upgrade, ask for that guarantee too.

Lean checks the proof against the Lean statement. The English is generated
mechanically and can be incomplete. Pieces the renderer cannot translate
stay visible as `⟦Lean: …⟧`. Use `--lean` to compare the original, or
`--format markdown` to include both in a pull request.

## Check sequences of events

A quota starts at zero. Each request consumes two units. Usage must never
exceed five. The [deliberately broken example](tests/fixtures/machine/MachineHumanTrace.lean)
accepts every request. `leanto check` finds the shortest sequence that
breaks the rule and prints the steps alongside a JSON trace.

```text
  Initial state  "0"
  Input "add2"   "2"
  Input "add2"   "4"
  Input "add2"   "6"  ← invariant violated
```

A machine specifies an initial state, a step function, the inputs to try
and the properties to check. Mark the step function with `@[leanto]` to
compile the same transition your model checks.

The checker explores reachable states within the model's bounds and
declared inputs. It can also check whether progress is inevitable under
specified fairness assumptions. For larger models such as
[Paxos](Examples/PaxosSymmetric.lean), symmetry reduction lets it check
one representative of a group of equivalent states.
[The guide](docs/guide.md#machines-leanto-check) explains the bounds,
certificates and how `leanto machines check` discovers machines.

## Compile the verified logic

Split $100 three ways, round each share, and you get $33.33 three times.
A cent is gone. This [Lean definition](Examples/SplitBill.lean) can't do
that: the theorem under it proves that the shares always add up to the
bill, for any amount and one or more people. `@[leanto]` marks what the
application can call.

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

For each exported function, `leanto gen` builds a proof that the
[target execution model](#what-is-proved) computes the same result as Lean.
The generated code below is excerpted from `leanto gen` output. Numbers
have arbitrary precision, as in Lean. Inside, the shares are a linked list.
The exported `split` returns the language's own array or list by calling
`splitHost`: a Lean twin of `split` over arrays, which leanto writes,
translates and proves with the rest, so the conversion is proved too.

<details>
<summary>TypeScript</summary>

```ts
/** Split `cents` between `people`. Each pays an equal part of what is left, so no cent is lost. */
export function splitCore(cents: bigint, people: bigint): rt.List<bigint> {
  if (people === 0n) {
    return null;
  }
  const share = rt.natDiv(cents, people);
  return { head: share, tail: splitCore(rt.natSub(cents, share), rt.natSub(people, 1n)) };
}

export function split(cents: bigint, people: bigint): readonly bigint[] { return splitHost(cents, people); }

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
    """Split `cents` between `people`. Each pays an equal part of what is left, so no cent is lost."""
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
# Split `cents` between `people`. Each pays an equal part of what is left, so no cent is lost.
def unchecked_split(cents, people)
  return nil if people == 0

  share = Rt.nat_div(cents, people)
  Rt::Cons.new(share, unchecked_split(Rt.nat_sub(cents, share), Rt.nat_sub(people, 1)))
end

# Split `cents` between `people`. Each pays an equal part of what is left, so no cent is lost.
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
// Split `cents` between `people`. Each pays an equal part of what is left, so no cent is lost.
func SplitCore(cents rt.Nat, people rt.Nat) *rt.List[rt.Nat] {
	if people == rt.NatOf(0) {
		return nil
	}
	share := cents.Div(people)
	return rt.Cons(share, SplitCore(cents.Sub(share), people.Sub(rt.NatOf(1))))
}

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
/** Split `cents` between `people`. Each pays an equal part of what is left, so no cent is lost. */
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
/// Split `cents` between `people`. Each pays an equal part of what is left, so no cent is lost.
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

## Proving properties

Sharing a definition keeps two services in agreement. A proof tells you
what the definition actually does.

Take a feature rollout. The requirement: raising the percentage never
removes a user who already has the feature. For each flag and user ID,
[the rollout code](Examples/FeatureFlags.lean) computes a bucket from 0
to 99:

```lean
@[leanto] def inRollout (flag userId : String) (percent : Nat) : Bool :=
  bucket flag userId < percent
```

The [specification](Specs/FeatureFlags.lean) states the requirement.
`∀` means "for all" and `→` means "implies".

```lean
def monotone : Prop :=
  ∀ flag userId p q, p ≤ q → inRollout flag userId p = true → inRollout flag userId q = true
```

The [proof](Proofs/FeatureFlags.lean) rests on the fact that a bucket
below `p` is also below any larger `q`. The same file proves that 0%
admits nobody and 100% admits everybody. If someone changes `<` to `≤`,
the 0% proof fails, because a user in bucket 0 would get the feature, and
the build stops.

## What to put in Lean

Pure decisions: values in, a decision out. The code that carries out the
decision, with its I/O, concurrency and authentication, stays in the
application and keeps its tests. An exported function can also call a
host callback with one or two scalar arguments. The host must supply a
function that agrees with the Lean one. See the [guide](docs/guide.md).

| Prove in Lean | Test in the application |
| --- | --- |
| A refund never exceeds the remaining refundable balance. | Two concurrent requests can't spend the same balance. |
| A suspended account can't approve a transfer. | The handler checks the authenticated account before sending the transfer. |
| Raising a rollout percentage keeps existing users in the rollout. | Both clients use the same flag name, user ID and percentage scale. |

An agent can write the specifications, the code and the proofs. Review
the specifications and their assumptions yourself, and treat a change to
an approved one as a change to the requirements.

## Quick start

From the repository root, with Docker running. The first command builds
the development image, the examples and `leanto`.

```sh
bin/dev --dev lake build -q Examples.SplitBill Proofs.FeatureFlags leanto
bin/dev --dev lake exe leanto --root .. review Specs.FeatureFlags Proofs.FeatureFlags
```

To reproduce the quota trace, run this separate example. It deliberately
fails three checks and exits with status 1. Look for `withinQuota`.

```sh
bin/dev --dev lake build -q tests.fixtures.machine.MachineHumanTrace
bin/dev --dev lake exe leanto --root .. check tests.fixtures.machine.MachineHumanTrace
```

Generate TypeScript for the bill and the rollout rules with these commands.

```sh
bin/dev --dev lake exe leanto gen Examples.SplitBill \
  --to ts --out ../.lake/readme-bill/ts
bin/dev --dev lake exe leanto gen Examples.FeatureFlags \
  --to ts --out ../.lake/readme-rollout \
  --proofs Specs.FeatureFlags Proofs.FeatureFlags
```

`.lake/readme-bill/ts/Examples/SplitBill.ts` has `split`.
`.lake/readme-rollout/Examples/FeatureFlags.ts` has a contract comment
above each function: `inRollout` lists three proved specifications, and
the hash function `fnv1a` says `specs: none`. With `--require-spec=all`,
gen refuses the module because `fnv1a` has no specification.

For another language, change `--to` to `py`, `rb`, `go`, `java` or `rs`
and use a separate output directory.

## What is proved

Two separate things:

1. **The Lean function meets its specifications.** Lean checks each
   proof. With `--proofs`, gen lists the proved specifications in the
   comment above each function. `--require-spec=all` fails the build if a
   public function has no specification or one of its specifications is
   not proved.
2. **The generated code computes what the Lean function computes.** gen
   proves this for every exported function, with or without `--proofs`,
   and writes nothing if a proof fails. It says nothing about whether you
   specified the right requirements.

The translation proof goes from the Lean definition to a
[small core language](Leanto/Core/Core.lean) and then to a
[model of how the target language runs it](Leanto/Verification/ToJSProof.lean),
for inputs that are valid Lean values. For TypeScript it goes on to the file:
the theorem is about the functions that gen writes, running the code of the
runtime. For the other languages the last step, writing the modeled
code as text, is checked rather than proved: gen reads the text of each
function back, compares what it does with the modeled code on every path,
and writes nothing if it can't show that they agree. That the runtime and
the target language behave as modeled is tested: generated programs are compared
with Lean's own answers ([conformance tests](tests/fixtures/small/SampleVectors.lean)). The public functions' conversion from the language's own arrays
is proved too (through the host twins above), except Java's copy of a
`List` into the runtime's array and Rust's move of a `Vec` into it.

leanto accepts a subset of Lean. Use a fold or recursion instead of a
`for` loop, and [Leanto.Map and Leanto.Set](Leanto/Core/Lib.lean) for
collections. Recursive data types you define yourself aren't supported
yet. [Paxos](Examples/Paxos.lean) and [Raft](tests/fixtures/small/Samples/Raft.lean) are
larger state machines written this way. Anything else is refused with the
line and the reason.

## Using it in your own project

Read [init.sh](init.sh). From your application's root, use a local
checkout of leanto or the installer for a published release.

**Local checkout** (replace the path with your own)

```sh
sh /path/to/leanto/init.sh --leanto-path /path/to/leanto
```

**Release installer** (requires the tag below to be published)

```sh
curl -sSfL https://raw.githubusercontent.com/jordw/leanto/v0.9.2/init.sh | sh
```

It creates a Lean project in `logic/` and connects generation to your
build:

- A TypeScript project gets `npm run logic:gen`, `logic:gen-dev`,
  `logic:check` and `logic:eval`, generating into `src/logic/`. Other
  languages get the same commands through `bin/logic`.
- `logic:gen` builds each model in `logic/<Name>/` (`Api.lean`,
  `Spec.lean`, `Proof.lean`), checks every proof, and lists the proved
  specifications in the generated comments. `logic:gen-dev` skips the
  specifications, for when a proof is being repaired; don't commit its
  output as final.
- It installs a skill for coding agents at `.agents/skills/leanto/SKILL.md`
  (mirrored for Claude) and a short block in `AGENTS.md`/`CLAUDE.md`
  pointing to it.
- Commit the generated `logic/bootstrap.sh`. On a fresh clone, the first
  `logic:check` or `bin/logic check` downloads the pinned, checksummed
  Lean toolchain into `$ELAN_HOME` (default `~/.elan`), asking first on
  a terminal (`LEANTO_BOOTSTRAP_YES=1` or `CI=true` answer yes), and
  works offline after that.

Generated code needs no package: gen writes the small runtime it uses
next to it.

A good first step: pick one rule you already test, have your agent move
the decision into Lean while keeping the existing tests, and review the
specification it proposes. Once you approve it, have the agent prove it
and call the generated code from the application. In CI, check the
proofs, regenerate the code, fail on unexpected differences and run the
application's tests.

The [guide](docs/guide.md) covers setup, each language and the workflow.

## More

- [Guide](docs/guide.md)
- Examples: [billing](apps/billing/), [a refund workflow](apps/refund/)
- [Changelog](CHANGELOG.md)

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). The bug report we most want is
generated code that gives a different answer from Lean; please use the
"Wrong output" issue template. For security issues, see
[SECURITY.md](SECURITY.md).

## License

[MIT](LICENSE).
