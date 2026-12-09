---
section: Fixed
---
- Release: the `npm` job of `release.yml` published `dist/leanto-runtime-X.tgz`
  by a bare path, which npm reads as a GitHub `owner/repo` shorthand (it ran
  `git ls-remote ssh://git@github.com/dist/...` and failed), so 0.5.0 had to
  be published to npm by hand, without a provenance attestation. The path is
  now `./dist/...`, and the `release` rehearsal job runs the same `npm
  publish` as a dry run. The docs no longer say that 0.4.0 and 0.5.0 carry
  provenance (docs/findings.md, 2026-12-09).
