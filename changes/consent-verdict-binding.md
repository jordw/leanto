---
section: Fixed
---
- Consent example (`apps/consent`, proposed specs in `proposals/`): a
  vector now pins execution to full `ActionDesc` equality — an action
  changed 1000 -> 999 with its digest field kept is refused and only
  the consented action runs. The proposed `signedLinkNeedsVerdict`
  spec is strengthened and proved: a non-low execute follows only a
  `linkVerdict true` answering this request's own `verifyLink` (same
  id and digest), not any `linkVerdict true` in the run; a proved spec
  adds that `actionDone true` while executing finishes `executedDone`.
  Expiry while verifying/executing is decided and documented (a tick
  there re-issues the wait; the host driver owns answering or
  abandoning the run).
