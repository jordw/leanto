---
section: Breaking
---
- Removed: the command that printed the old compiler's IR, before and after
  its lowering passes, as JSON or as a Lean transcription. That IR is internal
  to the removed compiler; the compiler that replaces it proves each
  translation inside `leanto gen` instead of printing a transcription for
  inspection, and refuses what it cannot prove.
