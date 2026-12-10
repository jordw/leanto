import Leanto

/-! Repro: a module that calls the generic Workflow helper `requests` (Leanto/Workflow.lean)
fails the strict TypeScript check: the helper's lowered Lean.ts builds a reversed list
`[...[{ tag: "await", state, request }]].reverse()` whose tag is widened to `string`. -/

namespace WorkflowList
open Leanto

def wf : Workflow Nat Nat Nat Nat Nat :=
  { start := fun n => .await n n, resume := fun s r => .done (s + r) }

@[leanto] def requestCount (n : Nat) : Nat := (Workflow.requests wf n [n]).length

end WorkflowList
