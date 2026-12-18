<p align="center"><img src="docs/logo.svg" alt="leanto: a lean-to shelter with a fire inside" width="140"></p>

# leanto

leanto compiles [Lean](https://lean-lang.org) to TypeScript, Rust, Python,
Ruby, Java and Go. For each function it generates, it also builds a proof,
checked by Lean, that the generated code computes the same result as the
Lean definition.

It is meant for the small part of an application where a mistake is
expensive: pricing, refunds, permissions, rollouts, state machines. You
write that logic in Lean, state the rules it has to follow, and prove
them. Your application calls the generated code like any other module.
Lean is only needed at build time.

This matters most when the code changes often, for example when a coding
agent maintains it. The agent can rewrite the implementation, and the
build fails if the rules you approved no longer hold.

[Quick start](#quick-start) · [Use it in your project](#using-it-in-your-own-project)

## Example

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

The generated code below is excerpted from `leanto gen` output. Numbers
have arbitrary precision, as in Lean. Inside, `foldl` becomes a loop over
a linked list; the exported `subtotal` takes the language's own array or
list and converts it.

**TypeScript**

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

function subtotalCore(items: rt.List<LineItem>): bigint {
  return subtotal_foldl(0n, items);
}

export function subtotal(items: readonly LineItem[]): bigint { return subtotalCore(__toCore__List_Examples_Cart_LineItem_(items)); }
```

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
    items_ = rt.from_host("subtotal: items", items, lambda: __toCore__List_Examples_Cart_LineItem_(items))
    if rt.bad_list(items_, lambda v: type(v) is not LineItem):
        raise rt.refused("subtotal: items", "a list of: LineItem", items_)
    return _subtotal_core(items_)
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
  def subtotal(items)
    items = Rt.from_host(items, "items") { __toCore__List_Examples_Cart_LineItem_(items) }
    Rt.list_of(items, "items") { |v| Rt.is(v, LineItem, "items") }
    unchecked_subtotal(items)
  end

  private

  def subtotal_foldl(init, a)
    while true
      return init if a.nil?
      init = init + a.head.unit_cents * a.head.qty
      a = a.tail
    end
  end

  def unchecked_subtotal(items) = subtotal_foldl(0, items)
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

func subtotal(items *rt.List[LineItem]) rt.Nat {
	return subtotalFoldl(rt.NatOf(0), items)
}

func Subtotal(items []LineItem) rt.Nat {
	return subtotal(toCore__List_Examples_Cart_LineItem_(items))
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
  Rt.List<LineItem> items_ = __toCore__List_Examples_Cart_LineItem_(items);
  if (Rt.badList(items_, each -> each == null)) throw Rt.refused("subtotal: items", "a list of: LineItem", items_);
  return subtotalUnchecked(items_);
}

private static BigInteger subtotalUnchecked(Rt.List<LineItem> items) {
  return subtotalFoldl(BigInteger.ZERO, items);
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

fn subtotal_core(items: rt::List<LineItem>) -> Nat {
    subtotal_foldl(Nat::ZERO, items)
}

pub fn subtotal(items: Vec<LineItem>) -> Nat {
    subtotal_core(to_core__List_Examples_Cart_LineItem_(items))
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

A proof covers only what you stated. If the hash function changes, every
statement above still holds, but users move between buckets. If
assignments have to survive such a change, state that the new bucket
function agrees with the old one, or keep tests for the assignments you
care about.

## What to put in Lean

Pure decisions: values in, a decision out. The code that carries out the
decision, with its I/O, concurrency and authentication, stays in the
application and keeps its tests.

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
[small core language](Leanto/Small/Core.lean) and then to a
[model of how the target language runs it](Leanto/Small/ToJSProof.lean),
for inputs that are valid Lean values. It does not cover the printers
writing exactly the modeled code, or the runtime and the target language
behaving as modeled. Those are tested: generated programs are compared
with Lean's own answers ([conformance tests](Small/SampleVectors.lean)).

leanto accepts a subset of Lean. Use a fold or recursion instead of a
`for` loop, and [Leanto.Map and Leanto.Set](Leanto/Small/Lib.lean) for
collections. Recursive data types you define yourself aren't supported
yet. [Paxos](Examples/Paxos.lean) and [Raft](Small/Samples/Raft.lean) are
larger state machines written this way. The full list is in
[what Lean leanto accepts](docs/provable-subset.md).

## Using it in your own project

Read [init.sh](init.sh), then run it in your project:

```sh
curl -sSfL https://raw.githubusercontent.com/jordw/leanto/v0.7.3/init.sh | sh
```

It creates a Lean project in `logic/` and connects generation to your
build:

- A TypeScript project gets `npm run logic:gen`, `logic:gen-dev`,
  `logic:check` and `logic:eval`, generating into `src/logic/`. Other
  languages get the same commands through `bin/logic`.
- `logic:gen` builds the code, the approved specifications in
  `logic/Specs/` and their proofs, and lists the proved specifications in
  the generated comments. `logic:gen-dev` skips the specifications, for
  when a proof is being repaired; don't commit its output as final.
- Proposed specifications go in `logic/proposals/`. They are proved
  there, and approved when a person moves them into `Specs/`.
- It installs a skill for coding agents at `.agents/skills/leanto/SKILL.md`
  (mirrored for Claude) and a short block in `AGENTS.md`/`CLAUDE.md`
  pointing to it.
- It commits `logic/bootstrap.sh`. On a fresh clone, the first
  `logic:check` or `bin/logic check` downloads the pinned, checksummed
  Lean toolchain into `$ELAN_HOME` (default `~/.elan`), asking first on
  a terminal (`LEANTO_BOOTSTRAP_YES=1` or `CI=true` answer yes), and
  works offline after that.

Generated code needs no package: gen writes the small runtime it uses
next to it.

To upgrade a project set up with 0.7, run `leanto init` (or `./init.sh`)
again. It keeps your Lean sources, specifications and proofs, updates the
scripts it wrote, adds the `Proposals` library to `lakefile.toml` if it is
missing, and installs the skill. A skill or script you edited is kept and
reported; `--force` replaces it.

A good first step: pick one rule you already test, have your agent move
the decision into Lean while keeping the existing tests, and review the
specification it proposes. Once you approve it, have the agent prove it
and call the generated code from the application. In CI, check the
proofs, regenerate the code, fail on unexpected differences and run the
application's tests.

The [guide](docs/guide.md) covers each language, and
[working with coding agents](docs/agents.md) covers the propose, prove,
approve, generate workflow.

## More

- [Working with coding agents](docs/agents.md)
- [Billing application](apps/billing/)
- [Refund workflow](apps/refund/) and [replaying traces](docs/workflows.md)
- [What Lean leanto accepts](docs/provable-subset.md)
- [Assumptions about networks and storage](docs/assumptions.md)
- [Changelog](CHANGELOG.md)

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). The bug report we most want is
generated code that gives a different answer from Lean; please use the
"Wrong output" issue template. For security issues, see
[SECURITY.md](SECURITY.md).

## License

[MIT](LICENSE).
