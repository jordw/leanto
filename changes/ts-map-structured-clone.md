---
section: Breaking
---
- TypeScript: `structuredClone` of a generated map throws `DataCloneError`
  where it returned `{}`, and a map has one own property, `contents` (seen
  by `Object.keys` and spread). Migration: clone `rt.toMap(m)`. A test that
  relied on `deepStrictEqual` passing for maps with different entries now
  fails: the test was wrong.
