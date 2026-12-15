---
section: Changed
---
- Docs: spell out what each proof gate actually requires (`--proofs`,
  `--require-spec` vs `=all`, `--validate`, `--require-proved`) and what to
  gate in CI. `--require-proved` is TypeScript and Rust only today; on
  Python, Ruby, Java and Go it refuses every function
  (docs/guide.md, "What to gate in CI").
