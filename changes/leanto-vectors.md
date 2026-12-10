---
section: Added
---
- `leanto vectors <Module> [--seed N] [--count N] [--out DIR] [--ts DIR] [--fn NAME]`:
  conformance vectors for a host's own exported functions. Lean draws arguments
  from the seed, computes the results, and writes them as JSON lines in the
  generated codecs' format; with `--ts DIR` it also writes a `node:test` file that
  replays them against the TypeScript `leanto gen` wrote. Functions it cannot
  draw from (generics, unions, recursive types, refinements, `Char`, `Int8`..`Int64`,
  `Float`, maps, ...) are refused with a reason and nothing is written
  (docs/guide.md, "Conformance vectors"; proposals/vectors.md).
