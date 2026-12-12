---
section: Changed
---
- `bin/test --stamp` no longer refuses an untracked file at the top of the
  repository that no lane can read (a personal notes file, a tool's cache
  directory). An untracked file inside a tracked directory, and a modified
  tracked file, still stop the stamp (`bin/stamp clean`, CONTRIBUTING.md, "The
  verification stamp").
