---
section: Fixed
---
- API JSON (`--json api`): an error that names a number now writes it as
  Lean writes it in all six languages (`{"m":1e-400}` is
  `got the number 0.0000000001e-390`, not `0` or a full decimal expansion;
  `-0.5` keeps its sign in Ruby, which dropped it; `1.5e300` is the
  expanded integer, not `1.5e+300`). Java no longer rejects
  `0e-3000000000` (accepted as `0`, as in Lean), and Ruby's API parser
  passes `allow_duplicate_key: true` so a repeated key keeps its last
  value on json 2.13+ instead of warning (3.0 refuses it). The TypeScript
  canonical runtime is again exactly its pre-API-JSON text. Cases are in
  `tests/vectors/ApiCodecs.lean`, replayed in every language.
