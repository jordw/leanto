---
section: Added
---
- Go: a workflow (a `@[leanto]` `Leanto.Workflow` with codable types, as
  TypeScript records them) gets a generated trace recorder,
  `WorkflowRecorder()`, over `rt.WorkflowRecorder`: its `Start` and `Resume`
  record the trace `leanto replay` reads, and `Text()` is the trace so far,
  byte for byte as Lean writes it (proposals/recorders.md,
  apps/refund/check/go/conformance_test.go).
