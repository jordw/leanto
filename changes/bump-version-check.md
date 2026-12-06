---
section: Fixed
---
- `bin/bump-version` keeps lines that tell history ("installs work from
  0.3.0 on", "in 0.3.0 every operation copied"), which it would have
  rewritten to the new version; `docs/go.md`'s `go get …@v<version>` is
  bumped; test inputs, the semver example's data and docs/releasing.md's
  example version are not. `bin/test` runs `bin/bump-version --check` for
  the next patch version, so a file that names the version in a new place
  fails there rather than at release.
