# TypeScript coverage, name by name (scratch scripts from proofs-e2e-ts-next)

- `hack.py`: patches tests/target-ts/Main.lean (never commit the patched file) to print
  `COV <name>` for each function ts_call_rep covers and `WHY <name> :: <reason>` otherwise.
- `hack_passes.py`: also runs gen's TypeScript passes (dropUnusedTypeParams, renameTyVars,
  eraseOptionBoxes, ListCursors.run, Own.run) in the tool's `lowerAll` (see docs/findings.md,
  "TypeScript's coverage tool checks an IR that gen does not print from").
- `covex.sh <out>`: per-module Examples coverage with the names; compare two runs with
  `comm -23 <(grep ^COV a | sort -u) <(grep ^COV b | sort -u)` (lost) and `comm -13` (gained).
Restore Main.lean with `git checkout tests/target-ts/Main.lean` after measuring.
