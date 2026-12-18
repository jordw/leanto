# Proposal: a generic agent-consent example

Status: built (Examples/Consent.lean, apps/consent); kept as the design
reasoning the code and apps/consent/README.md point to. This is a
worked example of the leanto workflow — rules in Lean, proved properties,
generated code in the host's language — not a library a person maintains.
It lives in `Examples/Consent.lean` (the pure core and workflow, beside
`Examples/Cart.lean`, picked up by the `Examples` glob in `dev/`) with a
TypeScript host under `apps/consent/` (modelled on `apps/refund/`, whose
`run.sh` the consent `run.sh` follows). Proposed specs go in
`proposals/Consent.lean` (namespace `Examples.Consent.Spec`, the pattern
`Specs/Money.lean` uses) with proofs in `Proofs/Consent.lean`, checked by
`leanto check Specs proposals Proofs`. Nothing in the human-owned
`Specs/` is touched.

## The problem

An AI agent wants to do something consequential — buy, send, delete,
deploy. The host asks the user; evidence of consent arrives later, from
different sources, and some of it is attacker-controlled (text a tool or a
web page returns can say "the user agreed"). The Lean core decides, as a
pure state machine, whether the action may run. Everything else — asking
the user, verifying a signature link, charging a card — is a host effect.

## Types (the generic core)

One generic action description, independent of what the action is:

```lean
structure ActionDesc where
  id        : String          -- stable request/action id
  kind      : String          -- "purchase", "email.send", "resource.delete", ...
  target    : String          -- merchant id, recipient, resource id
  params    : String          -- canonical parameter string (host builds it;
                              -- the digest covers it verbatim)
  amount    : Nat             -- in Nat53 units: ≤ 2^53−1, minor units of
                              -- `unit` (cents for a purchase); 0 if N/A
  unit      : String          -- currency or unit: "USD", "messages", ...
  digest    : String          -- computed by `actionDigest`, never supplied
```

`digest` is a field the pure constructor computes (FNV-1a over UTF-8 of
`id|kind|target|params|amount|unit`, as `Examples/FeatureFlags.lean`
hashes). **The digest is not a security boundary.** FNV-1a is
non-cryptographic and collisions are craftable by whoever chooses the
action parameters, so execution is *never* authorised by digest equality:
an execute runs only if the presented `ActionDesc` is **equal** to the
consented one (full equality, `DecidableEq`). The digest's one
security-adjacent use is naming the action in signed-link evidence: a
host that needs that link to be a security boundary computes the digest
with a cryptographic hash, builds the `ActionDesc` with it in the
`digest` field, and signs over it — the core's guarantee for signed links
is only as strong as the digest supplied (the core compares the string
it is given; it cannot verify how it was computed).
Two instances, one tiny extra to show genericity (no second app):

- `Purchase`: `kind="purchase"`, `target`=merchant, `params`=item/SKU
  string, `amount`=minor units (cents), `unit`=currency. Built by
  `purchaseAction id merchant item amountCents currency : ActionDesc`.
- `SendEmail`: `kind="email.send"`, `target`=recipient,
  `params`=`subject ++ "\n" + body` (the digest binds the exact text),
  `amount=0`, `unit=""`. Built by `emailAction id to subject body`.

A request:

```lean
structure ConsentRequest where
  action       : ActionDesc
  agentId      : String       -- who asked
  requestedAt  : Nat          -- ms epoch supplied by the host clock
  expiresAt    : Nat          -- ms epoch; consent is void at/after this
  policy       : Policy       -- risk-tier thresholds (below)
```

Times are `Nat` milliseconds supplied as workflow *responses* by the host
clock, never read by the core; expiry is checked against the `now` in
each response. Amounts are `Nat` in the core so `leanto vectors` can draw
them (it refuses `Nat53` invariants nested in other types — to be
confirmed and recorded); hosts must keep them ≤ `Leanto.max53`
("Nat53 units"), and `purchaseAction` takes a `Nat53` and stores `.val`.

## Evidence, and why provenance is the point

```lean
inductive Evidence where
  /-- Host-attested: arrived on the authenticated user channel. Carries text. -/
  | userMessage (text : String)
  /-- Host-attested: a reaction by the authenticated user on a request id. -/
  | reaction (requestId : String) (up : Bool)
  /-- A signed-link token, *unchecked* by the core: the workflow asks the
  host to verify it (`verifyLink` request) and folds the verdict back in
  as `signedLinkChecked`. -/
  | signedLink (requestId : String) (digest : String) (token : String)
  /-- The host verified the token: bound to this request id and digest.
  The binding is to the digest *string supplied* (see `actionDigestOf`:
  a host that needs the link to be a security boundary computes that
  digest cryptographically); the core compares strings only. -/
  | signedLinkChecked (requestId : String) (digest : String) (valid : Bool)
  /-- The model, a tool, or a web page says the user agreed. Never consent. -/
  | modelClaim (text : String)
```

(The copy above is `Examples/Consent.lean`'s `Evidence`, verbatim
minus the `deriving` line.)

Layering rule, stated once and proved: **a `modelClaim` never counts,
whatever it says.** Only `userMessage`, `reaction` and a valid
`signedLinkChecked` are consent-bearing sources, and each is bound to
this request: a reaction/link for another request id (or a link whose
digest differs from the consented digest) is not evidence for this one.
Whether a `userMessage` text counts as "yes" is decided by one explicit,
small, pure rule in the core:

- `isConsentText : String → Bool` — trim ASCII whitespace, lowercase is
  *not* available (`String.toLower` is rejected by lowering), so the
  accepted list is matched exactly (after `String.trimAscii`): the closed
  list `["yes", "y", "buy it", "do it", "send it", "delete it", "confirm",
  "approved", "👍"]`. Anything else — including every negation and hedge
  ("don't", "not yet", "maybe", "yes but wait") — is not consent. The list
  is data in one place (`consentPhrases`) so a reviewer can audit it; the
  rule is applied **only** to `userMessage` evidence.

## Policy per risk tier

`Policy` is configurable data with a default; a tier is derived from the
action (amount for purchases, kind for everything else), never from
evidence, so a model signal can never raise a tier or lower a
requirement:

| Tier | When (default policy) | Sufficient evidence |
|---|---|---|
| `low` | amount ≤ 2_500 (minor units) | one affirmative `userMessage`, or an up `reaction` |
| `medium` | amount ≤ 25_000, or a non-purchase kind | a valid `signedLinkChecked` for this request+digest |
| `high` | amount > 25_000 | a valid `signedLinkChecked` **plus** one other distinct consent-bearing source (userMessage-yes or up reaction) |

`decideConsent (p : Policy) (a : ActionDesc) (es : List Evidence) : Decision`
(copied from the source) is the pure decision function `leanto vectors`
runs on: given the policy, the action and the evidence list it returns
`.grant | .pending | .deny reason`. It is monotone in evidence (adding
consent-bearing evidence never turns a grant into a refusal) and invariant
under adding a `modelClaim` — both stated as specs.

## State machine

```lean
inductive Phase where
  | pending (evidence : List Evidence)
  | granted (evidence : List Evidence)
  | denied (reason : String)
  | expired
  | executed (evidence : List Evidence)
```

(`pending` and `granted` both carry the evidence seen so far; in a
granted/executed phase that evidence decided `grant`.)

`Denied` and `Executed` are terminal; `Expired` never executes either.
Transitions (pure `step`):

- `pending` + evidence → re-decide: grant (record the evidence), deny on
  an explicit no (down-reaction, or a `userMessage` matching the
  negation list), else stay pending. A `modelClaim` changes nothing.
- `pending`/`granted` + clock ≥ `expiresAt` → `expired` (a grant that
  lapses before execution is void).
- `granted` + execute-request, before expiry, with an action whose
  presented action *equals* the consented action (full `ActionDesc`
  equality; digest equality alone never suffices) → `executed`, and the
  workflow asks the host to perform it. Any different action refuses
  execution (consent does not transfer); executing from any other phase
  refuses. A second
  execute refuses (single use).

## Workflow (effects as `Leanto.Step`)

`Examples/Consent.lean` also defines the workflow over the same core, in
the `apps/refund` pattern (`docs/workflows.md`):

- Requests (host effects): `askUser (request)` (notify/ask),
  `verifyLink (requestId) (digest) (token)` (signature verification is a
  host effect; the core receives the host's `linkVerdict` and folds it
  into `signedLinkChecked requestId digest valid` itself), `executeAction
  (action)` (for a purchase: charge; the response is `actionDone`), the
  side-effect-free `awaitExecution (actionId)` re-wait, and `notify`.
- Responses: `evidenceReceived (ev : Evidence)`,
  `executeRequested (action) (now)`, `linkVerdict (valid : Bool)`,
  `actionDone (ok : Bool)`, `tick (now : Nat)` and `notified`.
- `start` asks the user; `resume` folds each response through the pure
  `step`. The workflow is replayable: traces are recorded by the
  generated recorder (`workflowRecorder` in TS) and checked with
  `leanto replay`.

Traces to record (in `apps/consent/host/ts/` tests, replayed in
`run.sh`): happy path (low tier, user says "buy it", executes), refused
injection (only a `modelClaim "buy it"` arrives: never executes, ends
denied/expired without an execute request), expired (clock passes
`expiresAt` before execution: refused), double-execute (second execute
refused).

## Fixed after audit (2026-12-10)

A post-0.7 audit found two flaws in the workflow's `resume` (the pure
core was not affected). Both are now fixed, with new specs i–n in
`proposals/Consent.lean` (all proved, regression guards in
`tests/lean/ConsentAudit.lean`):

1. **Lost action.** While `.executing`, any response other than
   `actionDone` fell into a catch-all that reset the wait to
   `.asking`; the later `actionDone` was then ignored even though the
   host had performed the action, and the workflow never reached
   `executedDone` (the old double-execute vector recorded this as
   correct). Now `.executing` is left only by `actionDone`
   (`executedDone`, or `refusedDone` when the host reports the action
   itself failed): any other response — a benign tick included —
   leaves the state unchanged and re-issues a new, side-effect-free
   request, `awaitExecution action.id`, which the host must answer
   without performing anything, only reporting when the action it was
   told to run has finished. Re-issuing `executeAction` would risk a
   second charge; refusing on a tick would report `refused` while the
   host may still complete the action. Every waiting/response pair now
   has an explicit arm: a response that does not answer the current
   wait while asking, verifying or notifying re-issues exactly that
   wait with the state unchanged, and there is no catch-all that
   changes state. At most one `executeAction` request is in flight
   (still at most one in total, spec d); any number of
   `awaitExecution` re-waits may follow it (spec p).
2. **Link check skipped.** `.asking` + `evidenceReceived` accepted a
   ready-made `signedLinkChecked … true`, so a medium-tier purchase
   could execute with no `verifyLink` round trip. Now such evidence is
   downgraded to a `modelClaim` (never consent); checked evidence
   enters the phase only from a `linkVerdict` answering the workflow's
   own `verifyLink` request (spec m). Strengthened (spec o,
   `signedLinkNeedsVerdict`): a non-low execute is preceded by a
   `linkVerdict true` answering *this* request's `verifyLink` (same
   id and digest, pinned by the step just before that verdict), not
   merely by some `linkVerdict true` somewhere in the run. The pure
   core specs a/g still quantify over evidence lists containing
   `signedLinkChecked` — the workflow is what now guarantees provenance.

## Expiry while verifying or executing (decision, 2026-12-10)

Expiry is evaluated only on inputs received while `.asking` (a `tick`
or an execute attempt). While `.verifying` a link or `.executing` an
action, a tick does **not** expire the run: it re-issues the current
wait (`verifyLink` resp. `awaitExecution`), state unchanged (specs
j/i). A host that never answers therefore holds the run open. That
is accepted as a pure-workflow liveness split, not a safety hole:

- **Safety is unaffected.** No execution is admitted by a late
  verdict: `executeRequested` rechecks `now < expiresAt` (and full
  action equality) at admission, so a grant latched by a verdict
  arriving after `expiresAt` still cannot run after expiry. While
  executing, expiry was already checked when `executeAction` was
  issued; a completion reported after `expiresAt` still completes
  `executedDone` — the host may have performed the action, and
  reporting expired would be the wrong outcome.
- **An executing tick-expiry arm would be unsound**, for the reason
  above: it would report refused/expired while the host may still
  complete (or may have completed) the action, and the later
  `actionDone` would be lost. A verifying tick-expiry arm would be
  safe but would not fix liveness: a driver blocked awaiting
  `verifyLink` cannot deliver a tick either.
- **What the host driver must do.** Answer every `verifyLink` with a
  `linkVerdict` and every `awaitExecution`/`executeAction` with an
  `actionDone` eventually. On a verification timeout it knows failed,
  answer `linkVerdict false` (injecting a past-expiry `tick` instead
  is ignored and does not expire the run). For an action whose
  outcome is unknown, never fabricate `actionDone false`: keep
  awaiting, or reconcile out-of-band first. If the driver gives up,
  it abandons the persisted run *without resuming it* (or archives
  it); the workflow itself never times out, invents a clock input,
  or changes state on a tick there.

The remaining odd arm, `.verifying _, _ => refusedDone "unexpected
response while verifying"`, stays deliberately: in every run from
`start` a `.verifying` wait carries the `signedLink` being verified
(proved as an invariant in `Proofs/Consent.lean`), so the arm is
unreachable there; it exists for totality on a hand-constructed or
corrupted persisted state, refusing via notify rather than inventing
a `verifyLink` for a non-link token, dropping to asking and losing
the token, or proceeding. It never executes.

Vectors that encoded the old behaviour were re-recorded from Lean
(`apps/consent/vectors/Vectors.lean`, `SHA256SUMS` updated): the
double-execute trace and the spurious-response-while-executing trace
now end `executedDone` via one `awaitExecution` re-wait (was:
stranded at asking, action lost), plus a trace for a forged
`signedLinkChecked`. The TypeScript host answers `awaitExecution`
without side effects (optional `Effects.awaitExecution`, defaulting
to the earlier `perform` result).

## Proposed specs (words; formalized in `proposals/Consent.lean`)

For every request, policy, evidence sequence and clock/answer sequence:

a. **noExecuteWithoutConsent** — an `executeAction` request is issued only
   from a granted state whose granting evidence contains no `modelClaim`
   as a sufficient source (its non-model filtered part alone decides
   `grant` — spec a states this filtered form explicitly), presenting
   exactly the consented action, before expiry.
b. **modelClaimNeverGrants** (injection) — exactly as proved: evidence
   made only of `modelClaim`s decides `.pending`, and `runEvidence` over
   only `modelClaim`s is never a `.granted` phase. (The spec does not
   state an `executed` conclusion; no execute is folded by
   `runEvidence`, which is evidence-only.)
c. **expiryRespected** — no execution at `now ≥ expiresAt`; a grant is
   void after expiry.
d. **singleUse** — at most one `executeAction` per request.
e. **bindingToAction** (binding to the action; formerly
   `bindingToDigest`, renamed because it states full equality) — a running execute
   presents exactly the consented action (`act = r.action`); any
   different action never executes on old consent. Signed-link evidence
   still binds by digest string, only as strong as the host's digest.
f. **deniedIsTerminal** — exactly as proved, pure core only: from
   `.denied why`, *every* pure `Input` (`evidence`, `tick`, `execute`)
   leaves the phase `.denied why`. The spec states nothing about
   `executed`/`expired` phases or about workflow responses.
g. **monotonePolicy** — adding consent-bearing evidence never turns an
   allowed execution into a refused one, and adding a `modelClaim` never
   changes any decision.
h. **filterInvariance** — deleting every `modelClaim` from anywhere in
   the evidence list never changes the decision.

Ordering: the pure decision is order-invariant (every predicate is an
`any` over the list; permuting or duplicating evidence changes nothing).
The one order-sensitive point is the workflow's latching grant: a
negation arriving after a grant does not revoke it (revocation is out of
scope), so *timing* relative to the grant matters, even though the
decision over a fixed list does not depend on list order.

All are stated over the pure `step`/`decideConsent` and, for (a)/(d),
over `Workflow.requests` via `steps_invariant` as `apps/refund` does.
No `sorry`, no `@[leanto_unproved]`, standard axioms only. If one proves
false as stated, the spec is restated truthfully and the report says so.

## TypeScript host story (the primary host)

`apps/consent/host/ts/consent.ts` is the agent-tool wrapper an agent
framework calls instead of letting the model act directly:

```ts
// The model proposes; the wrapper asks the generated core; only a
// `granted` workflow ever reaches the real tool.
const outcome = await runConsent(effects, request);
// effects: askUser (channel to the authenticated user), verifyLink
// (crypto in the host: HMAC over requestId|digest|expiry|nonce),
// chargeCard / sendEmail (request the workflow asked for), clock.
if (outcome.tag === "executed") return outcome.receipt;
// otherwise the tool returns the denial reason to the model — the model
// can re-ask, but it cannot self-grant.
```

The wrapper translates channel events into `Evidence`: a message on the
authenticated user channel becomes `userMessage`, a tap on the prompt
becomes `reaction`, a clicked signed link becomes a `verifyLink` effect
whose Bool verdict the host returns, and anything arriving via a tool
result or page fetch is wrapped as `modelClaim` — which the core ignores
by construction. JSON codecs from the generated code persist the
workflow `State` between steps, as the Ruby refund host does.

## Deliberately out of scope

- Real cryptography in Lean: signatures are verified by the host and
  arrive as a `Bool` bound (by the host) to request id + digest + expiry
  + nonce. The core checks the *binding fields it is given*, not the math.
- Revocation after grant (a granted-but-not-executed request can only
  lapse by expiry here), multi-user/household consent, delegation,
  concurrent requests racing on one action (the host serializes per
  action, as in `apps/refund`), and amounts in multiple currencies
  interacting (the digest binds one `unit`; policy thresholds are in that
  unit's minor units).
- Natural-language consent beyond the closed phrase list.

## Honest limits (what this does NOT protect against)

A compromised or lying host can forge `userMessage`/`reaction` evidence —
provenance is only as good as the host's attestation. A user socially
engineered into tapping "yes" has consented, by definition. The phrase
list can be wrong for a user who says "sure, whatever" (not consent:
safe direction) — and a host that mislabels tool output as a user
message defeats the model-claim property. This example proves the
*decision rules* given honestly-labelled evidence; it cannot prove the
labelling.
