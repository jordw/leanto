---
section: Changed
---
- Contributors: `Leanto/Lower.lean` is split into `Leanto/Lower/` (primitive
  tables, types, constants, code, the driver, inlining; `Lower.lean` lists
  the parts and keeps `lowerAll`), IR's simplifier passes are in
  `Leanto/IR/Simplify.lean`, and the helpers backends shared (names, codec
  helpers) are in `Leanto/Backend/Common.lean`, so no backend imports another.
  Dead code went too (InPlace's array rules, never enabled since Own.lean;
  63 prim arms equal to their backend's fallback). Generated code is
  byte-identical.
