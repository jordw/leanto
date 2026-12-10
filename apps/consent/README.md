# Agent consent: may the agent do this?

An AI agent proposes a consequential action (the first instance here is a
purchase; a tiny email instance shows the core is generic). The host asks
the user, evidence arrives later from different sources, and a pure Lean
core (`Examples.Consent`) decides whether the action may run. Everything
else — asking, verifying a signed link, charging — is a host effect. The
design is `proposals/consent-example.md`; the proved promises are the
proposed specs in `proposals/Consent.lean` (proved in `Proofs/Consent.lean`,
checked by `leanto check Specs proposals Proofs`).

| Path | Contents |
|---|---|
| `../../Examples/Consent.lean` | the core: generic `ActionDesc` with computed digest, tiered policy, provenance-typed `Evidence`, the pure state machine, and the `Leanto.Step` workflow |
| `host/ts/consent.ts` | the agent-tool wrapper: the model proposes, `buyWithConsent` runs the generated workflow, and the charge happens only on `executeAction` |
| `host/ts/consent.test.ts` | scripted user channels: happy path, refused injection (`modelClaim` "buy it" never executes), expiry, double execute, signed link, forged `signedLinkChecked` evidence (downgraded to a model claim; no verification round trip, no execution), denied; writes traces to `.lake/traces/` |
| `vectors/Vectors.lean` | Lean's own runs (`consent.json`, 14 scenarios, including an action changed 1000 -> 999 with its digest field kept — refused, since execution binds full `ActionDesc` equality; checksum committed in `SHA256SUMS`) |
| `vectors/decisions/` | `leanto vectors` output on the pure decision functions (`decideConsent`, `tierOf`, `isConsentText`, `evidenceSuffices`: 50 seeded draws each, committed, `--check`ed by `run.sh`) plus its generated TypeScript replay test |
| `check/conformance.test.ts` | the generated TypeScript takes Lean's steps on every vector, and its recorder reproduces Lean's trace byte for byte |
| `gen/` | generated code in all six languages, written by `run.sh` (never committed) |

`bin/dev sh apps/consent/run.sh` (the `apps` lane of `bin/test`) builds the
core and proofs, runs `leanto check`, generates all six languages, recomputes
the vectors (checked against `SHA256SUMS`), replays them with
`leanto replay`, checks the committed `leanto vectors` file (`--check`),
type-checks and runs the TypeScript conformance and host tests (the hosts
record traces), and replays those traces against the Lean model.

To replay a trace yourself, from the repo root (after `run.sh`):

```
(cd dev && lake exe leanto --root .. replay apps/consent/vectors/consent.json)
```

## What `leanto vectors` refused

Running `leanto vectors Examples.Consent` with no `--fn` refuses five
exports, each with its reason: `purchaseAction` (its `Nat53` parameter "is
not generated yet" — so core amounts are `Nat` in Nat53 units and hosts
pass a `Nat53` to the builder), `start`/`resume`/`workflow` (generic
`Leanto.Step`/`Workflow` results "are not generated yet" — the workflow is
checked by traces and `leanto replay` instead), and `stepPhase` (its
`Phase × ExecuteOutcome` pair result). The pure decision functions above
are generated and replayed; the workflow vectors are the conformance check
for the rest. Other languages are generation-checked in all six (that
`leanto gen` succeeds); step-for-step conformance against Lean's traces is
run in TypeScript, as in the host test.

## What this does not protect against

The core proves its rules given honestly labelled evidence. A compromised
host that forges `userMessage` evidence, a host that mislabels tool output
as a user message, or a user socially engineered into saying yes, all
defeat it — provenance is the host's attestation. Signature verification
is a host effect arriving as a Bool; revocation after grant and multi-user
consent are out of scope (see the design proposal). Execution binds to
the full consented `ActionDesc` (equality), never to its FNV-1a digest —
that digest is not a security boundary (collisions are craftable); it
only names the action for signed-link evidence, whose guarantee is only
as strong as the digest the host supplies (use a cryptographic hash
there).

## Fixed after audit (2026-12-10)

Two workflow flaws found by the post-0.7 audit are fixed (specs i–n in
`proposals/Consent.lean`, `tests/lean/ConsentAudit.lean`):

- While executing, only `actionDone` leaves the state. Any other
  response (a tick, a stray event) leaves it unchanged and re-issues
  the side-effect-free `awaitExecution` wait — never a repeated
  `executeAction` (which could charge twice) and never a refusal
  (a benign tick must not abort a charge in flight). The old
  double-execute vector recorded the lost action as correct; the
  re-recorded trace now ends `executedDone`. Hosts answer
  `awaitExecution` without performing anything (optional
  `Effects.awaitExecution` in `host/ts/consent.ts`).
- A ready-made `signedLinkChecked … true` delivered as evidence no
  longer counts: hosts must deliver the unchecked token
  (`signedLink`) and let the workflow's `verifyLink` round trip
  produce the verdict; anything else claiming to be already checked
  is downgraded to a `modelClaim` by the core. Proved strengthened
  (spec o): a non-low execute happens only after a `linkVerdict true`
  answering this request's own `verifyLink` (same id and digest).
- Expiry while verifying/executing (decision): a tick there does not
  expire the run (it re-issues the current wait); safety holds
  because execution rechecks `now < expiresAt` at admission, and a
  tick-expiry arm while executing would misreport an action the host
  may complete. The driver must eventually answer `verifyLink`/
  `actionDone` (a known-failed verification timeout answers
  `linkVerdict false`; an unknown action outcome is reconciled
  out-of-band, never fabricated), or abandon the persisted run
  without resuming it. See "Expiry while verifying or executing" in
  `proposals/consent-example.md`.

See "Fixed after audit" in `proposals/consent-example.md`.
