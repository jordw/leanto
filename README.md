<p align="center"><img src="docs/logo.svg" alt="leanto: a lean-to shelter with a fire inside" width="140"></p>

# leanto

**Your code will change. Your guarantees shouldn't.**

leanto lets you turn critical rules in an agent-written application into
machine-checked contracts. An agent can rewrite the implementation. Before
you ship it, [Lean](https://lean-lang.org) checks that the new code still
satisfies the rules you approved.

Write a rule once and generate **TypeScript, Python, Ruby, Go, Java or Rust**.
Your app calls the generated functions directly. Lean runs at build time.

[Quick start](#quick-start) · [Use it in your project](#using-it-in-your-own-project)

## One rule, six languages

Suppose the storefront and the billing service both calculate a cart
subtotal. Give them the same [Lean definition](Examples/Cart.lean).
The `@[leanto]` attribute marks what your application can call.

```lean
@[leanto] structure LineItem where
  sku       : String
  unitCents : Nat
  qty       : Nat

@[leanto] def subtotal (items : List LineItem) : Nat :=
  items.foldl (fun acc i => acc + i.unitCents * i.qty) 0
```

Here’s how each language adds up the items. The generator turns Lean’s
`foldl` into a loop and preserves its arbitrary-precision arithmetic.
These excerpts show the item type, the subtotal function and its helper.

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

export function subtotal(items: rt.List<LineItem>): bigint {
  return subtotal_foldl(0n, items);
}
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


def subtotal(items: rt.List[LineItem]) -> int:
    if rt.bad_list(items, lambda v: type(v) is not LineItem):
        raise rt.refused("subtotal: items", "a list of: LineItem", items)
    return _subtotal_foldl(0, items)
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
    Rt.list_of(items, "items") { |v| Rt.is(v, LineItem, "items") }
    subtotal_foldl(0, items)
  end

  private

  def subtotal_foldl(init, a)
    while true
      return init if a.nil?
      init = init + a.head.unit_cents * a.head.qty
      a = a.tail
    end
  end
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

func Subtotal(items *rt.List[LineItem]) rt.Nat {
	return subtotalFoldl(rt.NatOf(0), items)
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

public static BigInteger subtotal(Rt.List<LineItem> items) {
  if (Rt.badList(items, each -> each == null)) throw Rt.refused("subtotal: items", "a list of: LineItem", items);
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

pub fn subtotal(items: rt::List<LineItem>) -> Nat {
    subtotal_foldl(Nat::ZERO, items)
}
```

</details>

## What survives a rewrite?

Sharing a definition keeps two implementations in sync. A contract tells
you what must stay true when someone changes that definition.

Take a feature rollout. **Raising the percentage should never remove a
user who already has the feature.** For a given flag and user ID,
[the rollout code](Examples/FeatureFlags.lean) computes a bucket from
0 through 99.

```lean
@[leanto] def inRollout (flag userId : String) (percent : Nat) : Bool :=
  bucket flag userId < percent
```

The [specification](Specs/FeatureFlags.lean) gives the promise a precise
meaning. Read `∀` as “for every” and `→` as “implies”.

```lean
def monotone : Prop :=
  ∀ flag userId p q, p ≤ q → inRollout flag userId p = true → inRollout flag userId q = true
```

The [proof](Proofs/FeatureFlags.lean) uses the fact that a bucket below
`p` is also below any larger `q`. The same file proves that 0% admits
nobody and 100% admits everybody.

Change `<` to `≤` and the proof about 0% fails. A user in bucket zero
would get the feature. Lean catches the mistake when you build the proofs.

Now suppose an agent changes the hash function. The new version could
satisfy every statement above **and still move users between buckets**.
The proof compares two percentages using the same implementation. If
you also need assignments to survive a migration, specify that the new
bucket function agrees with the old one, or keep compatibility tests
for the assignments you care about.

## Where to draw the line

A good first module takes ordinary values and returns a decision. Put the
rule you need to preserve in its contract. Leave the code that acts on
the decision in your application.

| Prove in a leanto module | Test in the application |
| --- | --- |
| A refund never exceeds the remaining refundable balance. | Two concurrent requests can't spend the same balance. |
| A suspended account can't approve a transfer. | The handler checks the authenticated account before sending the transfer. |
| Increasing a rollout percentage keeps existing users in the rollout. | Both clients use the same flag name, user ID and percentage scale. |

The contract is a set of precise statements about the module. An agent can
draft those statements, implement the rule and write the proofs. **Review
the statements and their assumptions first.** Treat any change to an
approved contract as a change to the requirements.

## Quick start

Run the examples from the repository root with Docker running. The first
command builds the development image, the examples and `leanto`.

```sh
bin/dev --dev lake build -q Examples.Cart Proofs.FeatureFlags leanto
bin/dev --dev lake exe leanto gen Examples.Cart \
  --to ts --out ../.lake/readme-cart/ts --no-codecs
bin/dev --dev lake exe leanto gen Examples.FeatureFlags \
  --to ts --out ../.lake/readme-rollout \
  --proofs Specs.FeatureFlags Proofs.FeatureFlags
```

Open `.lake/readme-cart/ts/Examples/Cart.ts` to see the subtotal example.
Then open `.lake/readme-rollout/Examples/FeatureFlags.ts` and compare the
generated contracts. `inRollout` lists three proved properties. The hash
function `fnv1a` says `specs: none`. Both translations are proved.
Adding `--require-spec=all` rejects this module because the hash function
has no specification of its own.

For another language, change `--to` to `py`, `rb`, `go`, `java` or `rs`
and choose a separate output directory.

## What the build checks

There are two questions to ask about a generated function.

1. **Does the Lean function meet the contract?** Lean checks each proof
   against its statement. Pass `--proofs` to include the results in generated
   comments. Add `--require-spec=all` to require every public function to
   have a specification and every associated specification to be proved.
2. **Does the translation preserve the Lean function?** `leanto gen`
   constructs a proof for each exported function, even without `--proofs`. If it can't prove a translation, generation fails
   before writing the module. A successful translation alone says nothing
   about which business requirements you specified.

The proof connects the Lean definition to a [small core](Leanto/Small/Core.lean)
and then to a [model of target execution](Leanto/Small/ToJSProof.lean) for
inputs that represent valid Lean values. We still trust the printers to
emit the modeled code and the runtime and host language to behave as
modeled. We compare generated programs with Lean's answers in
[conformance tests](Small/SampleVectors.lean).

The generator supports a subset of Lean. For example, use a fold or
recursion for a `for` loop and [Leanto.Map or Leanto.Set](Leanto/Small/Lib.lean)
for collections. User-defined recursive data types aren't supported yet.
See [Paxos](Examples/Paxos.lean) and [Raft](Small/Samples/Raft.lean) for larger
state machines written in this style.

## Using it in your own project

Review [init.sh](init.sh), then run it in your project. It installs Lean
if needed, creates a Lean project in `logic/` that requires leanto, and
wires generation into your build.

```sh
curl -sSfL https://raw.githubusercontent.com/jordw/leanto/v0.8.0/init.sh | sh
```

For a TypeScript project it generates code into `src/logic/` and adds
`npm run logic:gen`, `logic:gen-dev`, `logic:check` and `logic:eval`;
other languages get the same commands through `bin/logic`. Normal
generation builds the rules, the approved specs in `logic/Specs/` and
their proofs, and writes the approved specs into the generated
comments; `gen-dev` regenerates from the rules alone while a proof is
being repaired (never commit its output as final). Draft specs live in
`logic/proposals/` -- proved there, but approved only when a person
moves them into `Specs/`. Init also installs the coding-agent skill at
`.agents/skills/leanto/SKILL.md` (mirrored for Claude) and a short
`AGENTS.md`/`CLAUDE.md` block pointing to it. The [guide](docs/guide.md)
covers each language; [working with coding agents](docs/agents.md)
covers the propose, prove, approve, generate workflow.

Upgrading a project scaffolded by 0.7: rerun `leanto init` (or
`./init.sh`) in it. It keeps your Lean sources, specs and proofs,
updates the scripts it wrote to the `gen`/`gen-dev` pair above, adds
the `Proposals` library to `lakefile.toml` if it is missing, and
installs the skill; a locally edited skill or script is kept and
reported (`--force` restores init's version).

Generated code needs no package: `leanto gen` writes the small runtime it
calls next to the code.

Nobody installs Lean by hand. `leanto init` commits
`logic/bootstrap.sh`, and the host commands above go through it: on a
fresh clone the first `logic:check`/`bin/logic check` downloads the
pinned, checksummed elan and Lean into `$ELAN_HOME` (default
`~/.elan`) — asking first on a terminal, or taking
`LEANTO_BOOTSTRAP_YES=1`/`CI=true` as consent — then reuses the cache
offline. A thin npm launcher (`npx leanto init`, in `npm/leanto/`)
does the same from Node; it is not published yet (see its README).

Start with one rule you already test. Ask your agent to extract the
decision, preserve the existing tests and propose a contract for review.
Once you approve it, have the agent prove it and call the generated code
from the existing application. In CI, check the proofs, regenerate the
code, fail on unexpected differences and run the application's tests.

## More

- [Working with coding agents](docs/agents.md)
- [Billing application](apps/billing/)
- [Refund workflow](apps/refund/) and [replaying traces](docs/workflows.md)
- [What Lean leanto accepts](docs/provable-subset.md)
- [Assumptions about networks and storage](docs/assumptions.md)
- [Changelog](CHANGELOG.md)

## Contributing

Contributions are welcome, and [CONTRIBUTING.md](CONTRIBUTING.md) explains
how. The bug report we most want is generated code that gives a different
answer from Lean. Please file it with the "Wrong output" issue template.
For security issues, see [SECURITY.md](SECURITY.md).

## License

[MIT](LICENSE). The vendored VERINA benchmark keeps its own license
(Apache-2.0, see [corpus/README.md](corpus/README.md)).
