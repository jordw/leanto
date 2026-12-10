---
section: Security
---
- Consent example (`Examples.Consent`): two workflow flaws fixed after
  audit. A response other than `actionDone` while executing no longer
  resets the workflow to asking and loses the performed action; only
  `actionDone` leaves executing, and any other response re-issues the
  new side-effect-free `awaitExecution` wait with the state unchanged
  (never a repeated `executeAction`, never a refusal on a benign
  tick), and mismatched responses elsewhere re-issue the current wait
  unchanged — there is no state-changing catch-all. A ready-made `signedLinkChecked` delivered as evidence is
  downgraded to a `modelClaim`: checked-link evidence now enters only
  from the workflow's own `verifyLink`/`linkVerdict` round trip, so a
  medium-tier purchase cannot execute on forged checked evidence.
  New proved specs i–n (`proposals/Consent.lean`), regression guards
  (`tests/lean/ConsentAudit.lean`), and re-recorded consent vectors
  (`apps/consent/`).
