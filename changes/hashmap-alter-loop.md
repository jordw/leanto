---
section: Changed
---
- `HashMap.alter` and `modify` in a `for` loop (or another `do` block) are
  rejected with a message that says so, why (Lean specialises them to
  their function, inlining it into its own hash table code), and what
  works (a fold, or `getD` with `insert`/`erase`); the message used to
  name an internal specialisation and list `alter` and `modify` as
  supported (audit/rb #21, docs/limitations.md).
