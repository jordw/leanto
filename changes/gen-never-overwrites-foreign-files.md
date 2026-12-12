---
section: Fixed
---
- `gen` (and `leanto vectors`) overwrote a file it had not written when a
  generated path landed on it, such as your own `__init__.py` on a first
  run into an existing package: the docs said it leaves such files alone.
  It now stops with exit 1, names every such file and changes nothing; a
  file identical to what it would write is accepted. Every target is
  checked before a stale file is removed, so a target that is a directory
  no longer leaves the tree half-updated (tests/genout/run.sh).
