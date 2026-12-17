---
section: Added
---
- `--require-spec=all` (with `leanto gen --proofs`): every spec that mentions
  a public function must be proved, not under assumptions, and not vacuous;
  the error names each spec that is not, with its file and status.
  `--require-spec=one` is spelled out as the default's alias.
- Vacuous specs: a proved spec whose statement says nothing (`\u2200 n, f n = f n`,
  `True`, `P \u2192 P`) is a warning in `leanto check` and in `gen --proofs`, never
  a failure, and under `--require-spec=all` it does not count as proved. Read
  from the statement's expression (Leanto/Vacuous.lean). `leanto check Specs
  proposals Proofs` of this repository has none.
