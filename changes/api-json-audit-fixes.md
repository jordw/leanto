---
section: Fixed
---
- API JSON (`--json api`): the six languages now agree with Lean on the
  edge inputs the audit found. TypeScript writes string-keyed maps with
  integer-like keys (`"9"`, `"10"`, …) in Lean's code point order, not
  JavaScript's numeric-first object order. A positive exponent over
  100000 is refused everywhere with Lean's `offset N: exponent too
  large`; a lone UTF-16 surrogate in a string or map key (escaped or
  raw) reads as U+FFFD in TypeScript, Java, Python and Ruby as in Lean,
  Go and Rust; Rust reports the first bad map entry in Lean's key
  order; TypeScript no longer calls a number an object; Python accepts
  integers of more than 4300 digits as out-of-range numbers. All cases
  are in `tests/vectors/ApiCodecs.lean`, replayed in every language.
- API JSON: `--json api` with `--runtime package` is now refused by
  TypeScript, Ruby and Python too (as Go, Java and Rust already did):
  the installed runtimes have no API helpers.
- Rust: an API codec function name that collided with another type's
  canonical codec name (a type named `T_api` beside `T`) is renamed
  deterministically (`_json` suffix) instead of being emitted twice.
