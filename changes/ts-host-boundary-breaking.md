---
section: Breaking
---
- TypeScript: `@[leanto]` functions check every argument on entry, through
  structures, options, pairs and union payloads (list, array and map
  elements too with `rt.setArgChecks("deep")`), and throw a named
  `TypeError`/`RangeError` for a value no Lean value is like (TS audit
  #15). A host that passed e.g. a `number` for a `bigint` now gets that
  error. Migration: convert with `rt.nat`/`rt.int`/`rt.uint`/`rt.str`, or
  decode with the codecs.
- TypeScript: a `match` on a union or enum value whose tag is none of its
  constructors throws a `TypeError` (`rt.badTag`) instead of returning
  `undefined`. Migration: none for valid values.
- TypeScript: map operations take the key type's `rt.KeyFn` (a generated
  hash and `==`) as an optional last argument. A map built with `rt.mapOf`
  that holds two keys Lean calls equal (differing only in extra properties)
  throws a `TypeError` when generated code first uses it. Migration: build
  such maps with keys of exactly their type's fields.
