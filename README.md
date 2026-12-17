<p align="center"><img src="docs/logo.svg" alt="leanto: a lean-to shelter with a fire inside" width="140"></p>

# leanto

**Your code will change. Your guarantees shouldn't.**

With leanto, you can turn a critical requirement into a machine-checked
contract. A coding agent can refactor the implementation or rewrite it
from scratch. If the new code no longer satisfies the contract, the proof
fails and the build stops.

Start with one decision in an existing app. Write the rule and prove it
in [Lean](https://lean-lang.org). leanto generates source code your app
can call in **TypeScript, Python, Ruby, Go, Java or Rust**. Your application
runs without Lean.

Take a feature rollout. Here's one promise worth preserving.

> When we raise the rollout percentage, everyone who already had the
> feature keeps it.

You can test that promise on a few accounts. Or you can put the decision
in a leanto module and prove it for **every flag, user and pair of
percentages**. Keep testing the code that loads the configuration, identifies
the user and shows the feature.

[Try the demos](https://jordw.github.io/leanto/) · [Run the example](#quick-start) ·
[Use the released version](#using-it-in-your-own-project)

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

## A small example

Here is the decision from [FeatureFlags.lean](Examples/FeatureFlags.lean).
Each flag and user ID maps to a stable bucket from 0 through 99.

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

The generated TypeScript is ordinary code.

```ts
export function inRollout(flag: string, userId: string, percent: bigint): boolean {
  return bucket(flag, userId) < percent;
}
```

Now suppose an agent changes the hash function. The new version could
satisfy every statement above **and still move users between buckets**.
The proof compares two percentages using the same implementation. If
you also need assignments to survive a migration, specify that the new
bucket function agrees with the old one, or keep compatibility tests
for the assignments you care about.

## Quick start

This branch includes an experimental generator called `leanto-small`.
With Docker running, run these commands from the repository root.
The first run builds the development image.

```sh
bin/dev --dev lake build Proofs.FeatureFlags
bin/dev --dev lake exe leanto-small gen Examples.FeatureFlags \
  --to ts --out ../.lake/rollout \
  --proofs Specs.FeatureFlags Proofs.FeatureFlags
```

Open `.lake/rollout/Examples/FeatureFlags.ts` to see the functions and
their contracts. Compare `inRollout`, which lists three proved properties,
with `fnv1a`, which says `specs: none`. Both translations are proved.
The stricter `--require-spec=all` check would reject this module because
the hash function has no specification of its own.

The generator also writes the TypeScript runtime.
For another language, change `--to` to `py`, `rb`, `go`, `java` or `rs`
and choose a separate output directory.

## What the build checks

There are two questions to ask about a generated function.

1. **Does the Lean function meet the contract?** Lean checks each proof
   against its statement. Pass `--proofs` to include the results in generated
   comments. Add `--require-spec=all` to require every public function to
   have a specification and every associated specification to be proved.
2. **Does the translation preserve the Lean function?** On this branch,
   `leanto-small` constructs a proof for each exported function, even
   without `--proofs`. If it can't prove a translation, generation fails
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

The [v0.7.3 release](https://github.com/jordw/leanto/releases/tag/v0.7.3)
uses Lean v4.36.0 and ships the earlier `leanto` generator. Its translation
checks and supported features differ from `leanto-small`. The
[installation guide](docs/guide.md#quick-start-leanto-init) covers the
released workflow. Review [init.sh](init.sh) before running the installer
in your project.

```sh
curl -sSfL https://raw.githubusercontent.com/jordw/leanto/v0.7.3/init.sh | sh
```

For a TypeScript project the installer creates a Lean project in `logic/`,
generates code into `src/logic/` and adds `npm run logic:gen` and
`npm run logic:check`.

Generated code calls a small runtime library: `@leanto/runtime` on npm and
`leanto-runtime` for Rust, Python and Ruby. The
[guide](docs/guide.md) has the install line for each language.

Start with one rule you already test. Ask your agent to extract the
decision, preserve the existing tests and propose a contract for review.
Once you approve it, have the agent prove it and call the generated code
from the existing application. In CI, check the proofs, regenerate the
code, fail on unexpected differences and run the application's tests.

## More

- [Working with coding agents](docs/agents.md)
- [Billing application](apps/billing/) and [database adapters](docs/adapters.md)
- [Refund workflow](apps/refund/) and [replaying traces](docs/workflows.md)
- [Examples and their specifications](docs/examples.md)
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
