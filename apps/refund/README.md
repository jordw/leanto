# Refund: a workflow with effects

A refund, the way a payments team runs it: load the payment, check the
amount, ask the payment provider over HTTP (retrying with backoff while it
is unavailable), record the refund, tell the customer. The rules are a
pure Lean state machine; TypeScript, Ruby and Python hosts perform the
effects. See [docs/workflows.md](../../docs/workflows.md) for the pattern.

| Path | Contents |
|---|---|
| `Refund/Workflow.lean` | the workflow: `start`, `resume` (`Leanto.Step`), the request and response types |
| `Specs/Refund.lean` | what it promises, for every sequence of responses: every provider call is idempotent, and there are at most 3 |
| `Proofs/Refund.lean` | the proofs (`leanto check Specs Proofs` pairs them up) |
| `gen/ts`, `gen/rb`, `gen/py/logic`, `gen/java`, `gen/go`, `gen/rs` | generated code, written by `run.sh` (a host repository commits it; leanto's repository commits no generated code) |
| `host/ts` | an interpreter over real HTTP (`fetch`), using the generated trace recorder; its test runs a provider on a local port |
| `host/rb` | durable jobs: the state is stored as JSON between steps, a timer resumes the job later |
| `host/py` | a synchronous worker loop |
| `vectors/` | Lean's own runs (`refund.json`: 11 scenarios, 40 seeded random runs, written by `run.sh`; its checksum is committed in `SHA256SUMS`) and the replay report of a host running hand-edited code |
| `check/` | conformance: the generated TS, Ruby, Python, Java, Go and Rust take Lean's steps; Java, Go and Rust (no host here) also write each trace, byte for byte as Lean's |

`bin/dev sh apps/refund/run.sh` (run by `bin/test`) builds the workflow and
proofs, generates the code, recomputes the vectors (checked against
`vectors/SHA256SUMS`), replays them with `leanto replay`, runs every check and host test
(the hosts write their traces to `.lake/traces/`), replays those traces,
and checks that the trace of a host running hand-edited generated code is
reported at the step it differs (`vectors/replay-patched.txt`).

To replay a trace yourself, from this directory (after `run.sh`, which
writes `vectors/refund.json`):

```
lake exe leanto replay vectors/refund.json        # all 51 vectors agree
lake exe leanto replay path/to/trace.json
```

## Specs

`Specs/Refund.lean` states `Spec.providerCallsIdempotent` (every provider
call is for the requested payment and amount, keyed by the refund's id) and
`Spec.providerCallsBounded` (at most `maxAttempts` provider calls);
`Proofs/Refund.lean` proves both, and `lake build` fails if either loses its
proof (`#leanto_check_specs`).

Not proved, and worth a spec: that `recordRefund` is only requested after
the provider accepted (its `providerRef` is the accepted one), and that a
refund is never requested for more than the payment's refundable amount
when it was loaded.

Out of scope: several refunds of one payment racing (the host serializes
them per payment), currencies, partial acceptance by the provider.
