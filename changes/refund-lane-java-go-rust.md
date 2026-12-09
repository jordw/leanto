---
section: Added
---
- apps/refund: the Java, Go and Rust generated code is checked in the refund
  lane (`apps/refund/run.sh`, which `tests/lanes/apps.sh` runs): each feeds
  Lean's responses to the workflow and must write each trace byte for byte as
  Lean's text (`apps/refund/check/java`, `check/go`, `check/rs`).
