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

A storefront and a billing service both compute a cart subtotal. With
leanto they share one [Lean definition](Examples/Cart.lean). `@[leanto]`
marks what the application can call.

```lean
@[leanto] structure LineItem where
  sku       : String
  unitCents : Nat
  qty       : Nat

@[leanto] def subtotal (items : List LineItem) : Nat :=
  items.foldl (fun acc i => acc + i.unitCents * i.qty) 0
```

For each exported function, `leanto gen` builds a proof that the
[target execution model](#what-is-proved) computes the same result as Lean.
The generated code below is excerpted from `leanto gen` output. Numbers
have arbitrary precision, as in Lean. Inside, `foldl` becomes a loop over
a linked list. The exported `subtotal` takes the language's own array or
list and calls `subtotalHost`: a Lean twin of `subtotal` over arrays,
which leanto writes, translates and proves with the rest, so the
conversion is proved too.

<details>
<summary>TypeScript</summary>

```ts
export interface LineItem {
  readonly sku: string;
  readonly unitCents: bigint;
  readonly qty: bigint;
}

function subtotal_foldl(init: bigint, a: rt.List<LineItem>): bigint {
  while (true) {
    if (a === null) {
      return init;
    }
    init = init + a.head.unitCents * a.head.qty;
    a = a.tail;
  }
}

export function subtotalCore(items: rt.List<LineItem>): bigint {
  return subtotal_foldl(0n, items);
}

export function subtotal(items: readonly LineItem[]): bigint { return subtotalHost(items); }

function subtotalHost(x0: readonly LineItem[]): bigint {
  return subtotalCore(rt.arrToList(x0));
}
```

</details>

<details>
<summary>Python</summary>

```python
@rt.record
class LineItem:
    sku: str
    unit_cents: int
    qty: int

    def __post_init__(self) -> None:
        if rt.bad_str(self.sku):
            raise rt.refused("LineItem.sku", "a str without half surrogate pairs", self.sku)
        if type(self.unit_cents) is not int or self.unit_cents < 0:
            raise rt.refused("LineItem.unit_cents", "an int, not negative", self.unit_cents)
        if type(self.qty) is not int or self.qty < 0:
            raise rt.refused("LineItem.qty", "an int, not negative", self.qty)

def _subtotal_foldl(init: int, a: rt.List[LineItem]) -> int:
    while True:
        if a is None:
            return init
        init = init + a[0].unit_cents * a[0].qty
        a = a[1]

def _subtotal_core(items: rt.List[LineItem]) -> int:
    return _subtotal_foldl(0, items)

def subtotal(items: tuple[LineItem, ...]) -> int:
    if rt.bad_types(items, LineItem):
        raise rt.refused("subtotal: items", "a tuple of LineItem", items)
    return _subtotal_host(items)

def _subtotal_host(x0: tuple[LineItem, ...]) -> int:
    return _subtotal_core(rt.list_of(x0))
```

</details>

<details>
<summary>Ruby</summary>

```ruby
class LineItem < Rt::Record
  attr_reader :sku, :unit_cents, :qty

  def initialize(sku, unit_cents, qty)
    @sku = Rt.string(sku, "LineItem#sku")
    @unit_cents = Rt.nat(unit_cents, "LineItem#unit_cents")
    @qty = Rt.nat(qty, "LineItem#qty")
  end

  # A copy with other values for some fields.
  def with(sku: @sku, unit_cents: @unit_cents, qty: @qty)
    LineItem.new(sku, unit_cents, qty)
  end
end

class << self
  def unchecked_subtotal(items) = subtotal_foldl(0, items)

  def subtotal(items)
    Rt.all(items, LineItem, "items")
    subtotal_host(items)
  end

  private

  def subtotal_foldl(init, a)
    while true
      return init if a.nil?
      init = init + a.head.unit_cents * a.head.qty
      a = a.tail
    end
  end

  def subtotal_host(x0) = unchecked_subtotal(Rt.list(x0))
end
```

</details>

<details>
<summary>Go</summary>

```go
type LineItem struct {
	Sku       string
	UnitCents rt.Nat
	Qty       rt.Nat
}

func subtotalFoldl(init2 rt.Nat, a *rt.List[LineItem]) rt.Nat {
	for {
		if a == nil {
			return init2
		}
		init2 = init2.Add(a.Head.UnitCents.Mul(a.Head.Qty))
		a = a.Tail
	}
}

func SubtotalCore(items *rt.List[LineItem]) rt.Nat {
	return subtotalFoldl(rt.NatOf(0), items)
}

func Subtotal(items []LineItem) rt.Nat {
	return subtotalHost(items)
}

func subtotalHost(x0 []LineItem) rt.Nat {
	return SubtotalCore(rt.ToList(x0))
}
```

</details>

<details>
<summary>Java</summary>

```java
public record LineItem(String sku, BigInteger unitCents, BigInteger qty) {
  public LineItem {
    if (Rt.badString(sku)) throw Rt.refused("LineItem.sku", "a string without half surrogate pairs", sku);
    if (Rt.badNat(unitCents)) throw Rt.refused("LineItem.unitCents", "a number, not negative", unitCents);
    if (Rt.badNat(qty)) throw Rt.refused("LineItem.qty", "a number, not negative", qty);
  }
}

private static BigInteger subtotalFoldl(BigInteger init, Rt.List<LineItem> a) {
  while (true) {
    if (a == null) {
      return init;
    }
    init = init.add(a.head().unitCents().multiply(a.head().qty()));
    a = a.tail();
  }
}

public static BigInteger subtotal(List<LineItem> items) {
  if (items == null) throw Rt.refused("subtotal: items", "a value, not null", items);
  Rt.Array<LineItem> items_ = Rt.Array.copyOf(items);
  if (Rt.badArray(items_, each -> each == null)) throw Rt.refused("subtotal: items", "an array of: LineItem", items_);
  return subtotalHost(items_);
}

public static BigInteger subtotalUnchecked(Rt.List<LineItem> items) {
  return subtotalFoldl(BigInteger.ZERO, items);
}

private static BigInteger subtotalHost(Rt.Array<LineItem> x0) {
  return subtotalUnchecked(Rt.listOf(x0));
}
```

</details>

<details>
<summary>Rust</summary>

```rust
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineItem {
    pub sku: String,
    pub unit_cents: Nat,
    pub qty: Nat,
}

fn subtotal_foldl(mut init: Nat, mut a: rt::List<LineItem>) -> Nat {
    loop {
        if a.is_empty() {
            return init;
        }
        init = &init + &a.head().unit_cents * &a.head().qty;
        a = a.tail();
    }
}

pub fn subtotal_core(items: rt::List<LineItem>) -> Nat {
    subtotal_foldl(Nat::ZERO, items)
}

pub fn subtotal(items: Vec<LineItem>) -> Nat {
    subtotal_host(&rt::Array::from(items))
}

fn subtotal_host(x0: &rt::Array<LineItem>) -> Nat {
    subtotal_core(rt::list_of(x0))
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
bin/dev --dev lake build -q Examples.Cart Proofs.FeatureFlags leanto
bin/dev --dev lake exe leanto --root .. review Specs.FeatureFlags Proofs.FeatureFlags
```

To reproduce the quota trace, run this separate example. It deliberately
fails three checks and exits with status 1. Look for `withinQuota`.

```sh
bin/dev --dev lake build -q tests.fixtures.machine.MachineHumanTrace
bin/dev --dev lake exe leanto --root .. check tests.fixtures.machine.MachineHumanTrace
```

Generate TypeScript for the cart and the rollout rules with these commands.

```sh
bin/dev --dev lake exe leanto gen Examples.Cart \
  --to ts --out ../.lake/readme-cart/ts --no-codecs
bin/dev --dev lake exe leanto gen Examples.FeatureFlags \
  --to ts --out ../.lake/readme-rollout \
  --proofs Specs.FeatureFlags Proofs.FeatureFlags
```

`.lake/readme-cart/ts/Examples/Cart.ts` has the subtotal.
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
for inputs that are valid Lean values. The last step, writing the modeled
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
curl -sSfL https://raw.githubusercontent.com/jordw/leanto/v0.9.1/init.sh | sh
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

<!-- ci rehearsal: README-only change -->
