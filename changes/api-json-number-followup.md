---
section: Fixed
---
- API JSON (`--json api`): a number named in an error is now written as
  Lean writes it on every API path in all six languages, not only in the
  string-keyed object codec. A number inside an API structure no longer
  reads `expected …, got an object` in TypeScript; big integers keep
  their digits (`12345678901234567890123`, not `1.2345678901234568e+22`
  in Python or `12345678901234568000000` in TypeScript); `0e-11` is
  `0.e-1`, as Lean writes it, not `0` in Ruby; a 5000-digit exponent
  prints exactly in Rust (which printed its cap) and is a located
  `DecodeError` in Python (which raised a raw `ValueError`). Cases are
  in `tests/vectors/ApiCodecs.lean`, replayed in every language. The
  canonical runtimes are unchanged (`bin/gen-diff main` shows only the
  API trees).
