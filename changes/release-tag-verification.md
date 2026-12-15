---
section: Changed
---
- CI: the weekly `slow.yml` now runs `bin/verify-release` on the latest
  release tag (job `release-tags`, also dispatchable with `what=release-tags`
  and an optional `version`), installing the published binary and every
  language's runtime from the real tag. Registry versions whose trusted
  publishing is still disabled are reported as skipped; enabled ones fail
  when missing.
