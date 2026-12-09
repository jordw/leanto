---
section: Fixed
---
- The repository checks out cleanly on macOS and Windows. Four test files
  had names that differed only in case (`Fixtures/PyClash/HTTPUtil.lean` and
  `HttpUtil.lean`, and three audit probes), so a case-insensitive checkout
  kept one and showed the other as modified. The second module of each pair
  now differs by an underscore (`Http_Util`), which still maps to the same
  Python and Rust file, and the Go audit's case-only probe is removed
  (Fixtures/ModuleClash.lean checks that case on module names). A per-push
  check (test.yml) rejects tracked paths that differ only in case.
