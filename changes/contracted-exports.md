---
section: Added
---
- `leanto contract <Module> --proofs <Module|Dir>...` prints each public
  function's contract as JSON, or Markdown with `--md`: the checks its entry
  point runs, the specs that mention it (directly or through a helper
  definition of the spec modules) with where they mention it (`result`, or
  `assumes` for a hypothesis only) and their status (`proved`, `proved under
  assumptions` for a spec that takes an assumption kit's `Faults` as a
  hypothesis, `explored within bounds` for a matching `leanto explore
  --record`, `tested only`, or `none`), and the translation line.
  `leanto gen ... --proofs` prints the same block in each public function's
  doc comment in all six languages, from one renderer; without `--proofs`
  generated code is byte-identical. A listed spec whose proof is missing, uses
  `sorry` or a non-standard axiom fails with its location. `--require-spec`
  (`=any`) fails when a function has no proved (or any) spec; `--check`
  (`gen`, `contract`, `explore`) fails on a stale block, JSON or record
  (Fixtures/Contract.lean, tests/contract/, proposals/rpc-interface.md).
- `leanto explore <Module> <model> --record <file>` writes the model's
  bounds, each property's verdict and states, leanto's version and a hash of
  the source files it was built from; `leanto contract --records <file|dir>...`
  and `gen --proofs --records` list a held property as `explored within
  bounds` on the functions the model mentions, only from a record whose hash
  matches the current source (a stale one is reported and ignored, and fails
  `--check`; `leanto explore --check <file|dir>...` checks records alone).
