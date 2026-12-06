---
section: Changed
---
- TypeScript: generated code and runtime.ts pass typescript-eslint's
  `recommendedTypeChecked` (18 findings before: empty `if` blocks,
  `unbound-method` on codecs, `no-this-alias`, …). An `if` with an empty
  branch is written with the condition negated instead. `Codec.encode` and
  `decode` declare `this: void`, so `xs.map(codec.encode)` passes
  `unbound-method`; point-free decoding over an array still wants
  `decode<Type>` (`Array.map` would pass the index as the path).
  A hand-written `Codec` object whose `encode`/`decode` use `this` no
  longer type-checks; build it with `rt.codec(impl)` instead, whose `impl`
  may.
