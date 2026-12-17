---
section: Changed
---
- Docs: spell out what each gate actually requires, now that there are only
  two. The translation proof is mandatory: `leanto gen` proves every function
  it writes and refuses the rest. The optional business-spec gate is
  `gen --proofs <Specs...> --require-spec` (one proved spec per function) or
  `--require-spec=all` (every spec that mentions it proved and not vacuous),
  and what to gate in CI (docs/guide.md, "What to gate in CI").
