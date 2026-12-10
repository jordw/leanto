---
section: Added
---
- Java: a workflow (a `@[leanto]` `Leanto.Workflow` with codable types, as
  TypeScript records them) gets a generated trace recorder,
  `workflowRecorder()`, over `leanto.rt.WorkflowRecorder`: its `start` and
  `resume` record the trace `leanto replay` reads, and `text()` is the trace
  so far, byte for byte as Lean writes it (proposals/recorders.md,
  apps/refund/check/java/Conformance.java).
