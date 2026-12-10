---
section: Added
---
- `leanto gen --json api` (TypeScript, Python, Ruby, Go, Java, Rust) writes API
  JSON codecs beside the canonical ones: `<T>ApiCodec` (named per language):
  `UInt8`/`UInt16`/`UInt32`, `Nat53` and `Int53` are JSON numbers, and a
  `Std.HashMap String v` is an object keyed by its strings. The decoder accepts
  any number whose exact value is an integer in range (`4`, `4.0`, `4e0`), and
  takes the last value of a repeated key. Canonical output is unchanged without
  the flag. The Lean side has `EncodeApiJson` and `DecodeApiJson`
  (proposals/api-json.md, docs/typescript.md "API JSON").
