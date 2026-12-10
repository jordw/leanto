---
section: Added
---
- Ruby: a workflow (a `@[leanto]` `Leanto.Workflow` with codable types, as
  TypeScript records them) gets a generated trace recorder,
  `workflow_recorder`, a module function returning a
  `Leanto::Rt::WorkflowRecorder`: its `start` and `resume` record the trace
  `leanto replay` reads, and `text` is the trace so far, byte for byte as
  Lean writes it (proposals/recorders.md, apps/refund/check/conformance_test.rb).
