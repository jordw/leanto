---
section: Changed
---
- `leanto init --leanto-path <dir>` and `init.sh --leanto-path` write the
  checkout's path in `lakefile.toml` relative to the lakefile
  (`path = "../../leanto"` for a checkout beside the project), so a project
  builds on any machine with that layout, not only where leanto was checked
  out. A lakefile that requires leanto from an absolute path draws a warning
  from both: other machines and CI cannot build it, so commit a git `rev`
  instead. A `--leanto-path` given to `init.sh` is relative to the directory
  you run it in (it was taken from `logic/`).
