---
section: Added
---
- `bin/patch-release <version> <commit>...` runs a patch release unattended:
  it cuts `release-<version>` from the latest `v*` tag, cherry-picks the
  commits, bumps the version, writes the changelog, runs `bin/test --update`
  and `bin/test --stamp`, pushes the release branch, tags the stamped commit,
  watches the release workflow, asks JitPack to build the tag, runs
  `bin/verify-release --strict`, and merges the branch into `main` (locally).
  `--dry-run` does everything that is local and pushes nothing; `--from <step>`
  resumes after a failed step (docs/releasing.md, "Patch releases").
