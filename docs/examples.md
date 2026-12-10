[← README](../README.md)

# Examples

Small programs whose specs are proved in [`Specs/`](../Specs/) and
[`Proofs/`](../Proofs/). For each one, Lean evaluates the original
definitions to produce test vectors, and all six languages must reproduce
those results.

## Feature flags: percentage rollouts

[`Examples/FeatureFlags.lean`](../Examples/FeatureFlags.lean): a user's bucket
for a flag is 32-bit FNV-1a over the UTF-8 bytes of `flag ++ ":" ++ userId`,
modulo 100; `inRollout flag userId p` is `bucket < p`. **Proved:** buckets
are below 100, raising `p` only adds users, 0% admits nobody, and 100% or
more admits everybody. **Tested:** all six languages put 1,326 flag/user
pairs (ASCII, empty, every UTF-8 length) in the same buckets as Lean.

```ts
export function fnv1a(bytes: readonly bigint[]): bigint {
  return bytes.reduce((h: bigint, b: bigint): bigint => BigInt.asUintN(32, (h ^ BigInt.asUintN(32, b)) * 16777619n), 2166136261n);
}

export function bucket(flag: string, userId: string): bigint {
  return rt.natMod(fnv1a(rt.utf8(flag + ":" + userId)), 100n);
}
```

## Money: formatting and parsing cents

[`Examples/Money.lean`](../Examples/Money.lean): `format : Int → String`
(`-123456 ↦ "-$1,234.56"`, `5 ↦ "$0.05"`) and `parse : String → Option Int`.
**Proved:** `parse s = some x` exactly when `s` is `format x` or `format x`
without its separators, so `parse (format x) = some x` for every `x`, and
strings without digits or with separators anywhere else are rejected (no
leading zeros, no `"-$0.00"`).

```python
def format_(cents: int) -> str:
    n = abs(cents)
    ...
    return y + "$" + "".join(list_append_tr(group_thousands(digits(rt.nat_div(n, 100))), rt.list_cons(".", y2)))
```

## Validators: Luhn and IBAN

[`Examples/Validators.lean`](../Examples/Validators.lean): `luhnValid`,
`luhnCheckDigit`, `ibanValid` (spaces ignored, mod 97 over the rearranged
string, letters as 10..35) and `ibanCheckDigits`. **Proved:** appending
`luhnCheckDigit s` to digits `s` gives a valid number; changing any one
character of a valid Luhn number makes it invalid; a country code, its
`ibanCheckDigits` and a BBAN of 1–30 digits and capitals always validate.

```rust
pub fn luhn_sum(x: List<Nat>, x2: bool) -> Nat {
    if x.is_empty() { Nat::from(0) } else {
        let head = x[0].clone();
        let tail = x.skip(1);
        let y = if x2 { luhn_double(head) } else { head };
        y + luhn_sum(tail, !x2)
    }
}
```

## Semantic versioning

[`Examples/Semver.lean`](../Examples/Semver.lean): `Version.parse` (the semver
2.0.0 grammar: no leading zeros, `-pre.release`, `+build`), `Version.compare`
(precedence), `Version.toString`, and `satisfies range v` for npm-style
ranges (`>=1.2.0 <2.0.0`, `^1.2.3`, `~1.2.3`, `=`, `||`; full versions only,
no `1.x`; pre-releases compare by precedence, without npm's extra
same-tuple rule). Vectors: 69 parses, 1,024 comparisons, 999 range checks.

**Spec** ([`Specs/Semver.lean`](../Specs/Semver.lean)): `compare` is a total
preorder (`Std.TransCmp`) whose `.eq` is exactly equal major, minor, patch
and pre-release, and a pre-release ranks below its release. Numbers and
identifiers print and parse back. The whole-string parse/print round trip
is stated but not proved, because `String.splitOn` has no library lemmas;
the vectors check it instead.

```python
def comparator_test(c: Comparator, v: Version) -> bool:
    o = version_compare(v, c.version)
    x2 = c.op
    match x2:
        case "lt":
            return ordering_is_lt(o)
        case "le":
            return ordering_is_le(o)
        ...
```

## Observed-remove set (CRDT)

[`Examples/ORSet.lean`](../Examples/ORSet.lean): replicas of a set of strings
that add and remove independently and merge states in any order. Each add
carries a unique tag (replica id, counter). The state is two
`Std.HashSet`s of `(element, tag)`: every add seen, and every add seen
removed. Vectors: 120 seeded runs of 1 to 4 replicas (2,964 adds, removes
and merges), in which every language ends with Lean's element sets.

**Spec** ([`Specs/ORSet.lean`](../Specs/ORSet.lean)): `merge` is commutative,
associative and idempotent up to set equality, and every observation
respects it. An add survives any concurrent remove that had not seen its
tag, while a remove deletes every add it had seen. In every execution tags
are unique, so add-wins holds between any two replicas.

```rust
pub fn state_merge(a: State, b: State) -> State {
    State { adds: a.adds.union(&b.adds), removed: a.removed.union(&b.removed) }
}
```

## Paxos and Raft

[`Examples/Paxos.lean`](../Examples/Paxos.lean) and
[`Examples/Raft.lean`](../Examples/Raft.lean) implement the two protocols
as you would for a simulation: nodes are values, there is a step function
per message, and a seeded scheduler delivers, drops, duplicates and
reorders packets and crashes nodes. **Proved:** Paxos never lets two
nodes choose different values, under any loss, duplication or reordering;
Raft never has two leaders in one term, in any execution including
crash-restarts. **Tested:** 240 Paxos and 180 Raft runs computed by Lean are
reproduced step for step in all six languages.

Raft also has an **assumption kit** ([`Examples/RaftKit.lean`](../Examples/RaftKit.lean),
[assumptions.md](assumptions.md)). It states in Lean the network and
storage faults the proof allows, and proves that they are the spec's model.
The explorer shows which forbidden fault breaks which property, and a
TypeScript harness checks that a host stays within the allowed faults.

## A whole app

[`apps/billing/`](../apps/billing/) is subscription billing as a SaaS product
needs it (plans and seats, prorated plan changes, coupons, tax, account
credit, invoices, refunds, retries of failed payments), called from
TypeScript and Ruby host code. [Its README](../apps/billing/README.md) has
the details.

## A workflow with effects

[`apps/refund/`](../apps/refund/) is a refund as a pure state machine
(`Leanto.Step`): load the payment, check the amount, call the payment
provider over HTTP with retries and backoff, record the refund, email the
customer. **Proved:** whatever the database, provider and clock answer,
every provider call carries the refund's idempotency key, payment and
amount, and there are at most three. **Tested:** 51 runs computed by Lean
are reproduced by the generated TypeScript, Ruby and Python, and the hosts'
recorded traces agree with the model under `leanto replay`
([docs/workflows.md](workflows.md)).

## Agent consent

[`Examples/Consent.lean`](../Examples/Consent.lean) and
[`apps/consent/`](../apps/consent/): may an AI agent carry out an action
that needs the user's consent? The action is generic (kind, target,
parameters, amount, unit, and a digest the core computes); a purchase is
the first instance and a tiny email instance shows it is generic.
Evidence carries its source — a host-attested user message or reaction, a
signed link the host verifies, or a `modelClaim` from the model or a tool
— and a tier policy (by amount/kind, never by evidence) decides which
sources suffice. A `modelClaim` never counts, whatever it says: that is
the prompt-injection property, and whether a user message counts as “yes”
is one closed, audited phrase list applied only to user-channel text.

**Proposed spec** ([`proposals/Consent.lean`](../proposals/Consent.lean),
proved in [`Proofs/Consent.lean`](../Proofs/Consent.lean); nine specs, all
proved): no execution without granting non-model evidence presenting
exactly the consented action (full equality, not merely its FNV digest)
and before expiry (pure and in the workflow), a model claim never grants,
expiry is respected, single use (pure and in the workflow), binding to
the action, denied is terminal, the policy is monotone and blind to model
claims, and deleting every model claim from the evidence never changes a
decision (filter invariance). **Tested:** ten runs computed by Lean (happy
purchase, refused injection, expiry, double execute, signed link, changed
action, email) are replayed against the model with `leanto replay`,
reproduced step for step by the generated TypeScript through its trace
recorder, and the pure decision functions carry 50 seeded `leanto vectors`
draws each, replayed in TypeScript. The TypeScript host is an agent-tool
wrapper: the model proposes, the generated core decides, and the charge
happens only on `executeAction`. What it does not protect against — a host
that forges evidence, a user socially engineered into yes — is stated in
[`apps/consent/README.md`](../apps/consent/README.md).
