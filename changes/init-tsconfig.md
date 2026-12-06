---
section: Fixed
---
- `leanto init` in a TypeScript project with no `tsconfig.json` writes one
  (`nodenext`, `rewriteRelativeImportExtensions`, `strict`, output in
  `dist/`): the generated code imports `./Name.ts`, which plain `tsc`
  rejected without such a setting (TS5097). tests/init checks `tsc` and
  `node` on its output.
