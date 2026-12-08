---
section: Added
---
- Release: `bin/verify-release <version>` installs a published release from
  its tag in every language, the way a user does (checksums checked, then
  each runtime's install and its printed version; `--only`, `--strict`), and
  the release path is rehearsed in CI before any tag: `slow.yml`'s `release`
  job runs `bin/release` on a fresh runner and checks what it packs
  (docs/releasing.md, steps 4 and 8).
