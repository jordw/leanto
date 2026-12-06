---
section: Added
---
- Go: a consuming entry point `<Function>Consume` for each `@[leanto]`
  function that would update an argument's slices in place if it owned
  them, as TypeScript has (`s = app.StepConsume(s, e)`: O(1) per event
  where `Step` copies the slices it updates, O(n)). The caller passes a
  value nothing else holds and never uses it, or a slice read from it,
  again; Go has no development check of that promise (docs/guide.md,
  "Driving a state machine from host code"; docs/go.md; samples/Go F1).
