---
section: Added
---
- `Float` (IEEE-754 binary64) is now supported: the arithmetic, comparisons,
  `Float.ofNat`/`ofInt`/`ofScientific`, the truncating `Float.toUInt8`..
  `toUInt64`, `isNaN`/`isInf`/`isFinite`, `floor`/`ceil`/`round`, `abs`,
  `min`/`max`, `sqrt`, `pow` and `toString`, edge for edge (NaN, ±Inf, ±0,
  ties-to-even rounding, division by zero; `pow` follows the host's libm,
  so it is not bit-identical across platforms). A `Float` in JSON is its
  IEEE-754 bits as `"0x"` + 16 hex digits, so every value round-trips
  exactly in all six languages. `Float32` stays unsupported.
