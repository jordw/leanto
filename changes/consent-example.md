---
section: Added
---
- New example, agent consent (`Examples/Consent.lean`, `apps/consent/`):
  a generic pure decision core for whether an AI agent may act, with
  provenance-typed evidence (a model claim never counts as consent),
  a tiered policy, proposed specs proved in `Proofs/Consent.lean`, a
  `Leanto.Step` workflow with replayable traces (execution binds to the
  full consented action by equality, not by its non-cryptographic
  digest), a TypeScript agent-tool
  wrapper, and `leanto vectors` on the pure decision functions. Design:
  `proposals/consent-example.md`.
