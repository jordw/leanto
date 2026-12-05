# Refund: a workflow with effects

A refund, the way a payments team runs it: load the payment, check the
amount, ask the payment provider over HTTP (retrying with backoff while it
is unavailable), record the refund, tell the customer. The rules are a
pure Lean state machine; TypeScript, Ruby and Python hosts perform the
effects. See [docs/workflows.md](../../docs/workflows.md) for the pattern.

| Path | Contents |
|---|---|
| `Refund/Workflow.lean` | the workflow: `start`, `resume` (`Leanto.Step`), the request and response types |
| `Proofs/Refund.lean` | for every sequence of responses: every provider call is idempotent, and there are at most 3 |
| `gen/ts`, `gen/rb`, `gen/py/logic` | generated code, committed, regenerated and diffed by `run.sh` |
| `host/ts` | an interpreter over real HTTP (`fetch`), using the generated trace recorder; its test runs a provider on a local port |
| `host/rb` | durable jobs: the state is stored as JSON between steps, a timer resumes the job later |
| `host/py` | a synchronous worker loop |
| `vectors/` | Lean's own runs (`refund.json`: 11 scenarios, 40 seeded random runs) and the replay report of a host running hand-edited code |
| `check/` | conformance: the generated TS, Ruby and Python take Lean's steps |

`bin/dev sh apps/refund/run.sh` (run by `bin/test`) builds the workflow and
proofs, checks the committed generated code is current, recomputes the
vectors, replays them with `leanto replay`, runs every check and host test
(the hosts write their traces to `.lake/traces/`), replays those traces,
and checks that the trace of a host running hand-edited generated code is
reported at the step it differs (`vectors/replay-patched.txt`).

To replay a trace yourself, from this directory:

```
lake exe leanto replay vectors/refund.json        # all 51 vectors agree
lake exe leanto replay path/to/trace.json
```

## Proposed specs

`Proofs/Refund.lean` proves these as plain theorems: this app has no
`Specs/` (specs are human-owned). As `Spec` definitions they would read:

```lean
namespace Spec

/-- Every call to the payment provider is for the requested payment and
amount, and carries the refund's id as its idempotency key: retrying after
a timeout cannot refund twice. -/
def providerCallsIdempotent : Prop :=
  ∀ (input : RefundRequest) (responses : List Response) p a k,
    .providerRefund p a k ∈ workflow.requests input responses →
      p = input.paymentId ∧ a = input.amountCents ∧ k = input.refundId

/-- At most `maxAttempts` calls to the provider per refund, whatever it
answers. -/
def providerCallsBounded : Prop :=
  ∀ (input : RefundRequest) (responses : List Response),
    ((workflow.requests input responses).filter Request.isProviderCall).length ≤ maxAttempts

end Spec
```

Not proved, and worth a spec: that `recordRefund` is only requested after
the provider accepted (its `providerRef` is the accepted one), and that a
refund is never requested for more than the payment's refundable amount
when it was loaded.

Out of scope: several refunds of one payment racing (the host serializes
them per payment), currencies, partial acceptance by the provider.
