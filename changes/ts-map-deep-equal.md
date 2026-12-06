---
section: Fixed
---
- TypeScript: `assert.deepStrictEqual` (and `deepEqual`) called any two
  maps from generated code equal; they now compare entries.
  `JSON.stringify` of a map writes `[[key, value], …]` (a set: `[key, …]`)
  instead of `{}` (TS audit #6).
