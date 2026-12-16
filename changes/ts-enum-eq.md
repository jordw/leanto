---
section: Added
---
- Correctness/Target/TS: `a === b` and `a !== b` on enum values (`enum_eq`) are
  in TypeScript's checked subset, with a checker kind for enum strings given to
  enum fields, constructors and locals (`ESimK.enum_eq`, `ESimK.enum_neq`).
  `Consent.tierOf` is now covered by `ts_call_rep`.
