---
section: Fixed
---
- crates.io: the `leanto-runtime` crate named the category
  `development-tools::code-generators`, which crates.io does not have, so
  0.7.0's upload was refused (HTTP 400) after the GitHub release and npm
  publish; 0.7.0 is not on crates.io. The category is now
  `development-tools`, and `bin/crates-upload --dry-run` (run before any
  token is minted) checks categories against crates.io's list
  (tests/packaging/crates.sh).
