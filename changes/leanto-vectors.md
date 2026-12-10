---
section: Added
---
- `leanto vectors <Module> [--seed N] [--count N] [--out DIR] [--ts DIR] [--fn NAME]
  [--skip-refused [--allow-partial]] [--check]`: conformance vectors for a host's
  own exported functions. Lean draws arguments from the seed, computes the results,
  and writes them as JSON lines (the first line a header with the format and draw
  versions) in the generated codecs' format; with `--ts DIR` it also writes a
  `node:test` file that replays them against the TypeScript `leanto gen` wrote.
  Covers `Char`, `Int8`..`Int64`, `Float` (its special values drawn on purpose),
  unions, and structures' proof fields (drawn by rejection). `--check` regenerates
  in memory and fails if the committed files differ. Functions it cannot draw from
  (generics, recursive types, refined fields, maps, ...) are refused with a reason
  and nothing is written; `--skip-refused` writes the rest and exits 1 unless
  `--allow-partial` (docs/guide.md, "Conformance vectors"; proposals/vectors.md).
