---
section: Added
---
- The public API that generated code shows host code is now snapshotted
  (`tests/abi/`, compared by `bin/test`): for `Examples.Money`,
  `Examples.Validators`, `Examples.Cart` and `Examples.FeatureFlags`, in
  every language, with Rust both by value and with `--borrow-params`. A change
  to a name, parameter or signature shows up there as a reviewed diff, and a
  diff in it is a breaking-change review item (CONTRIBUTING.md, "The public
  API snapshot").
