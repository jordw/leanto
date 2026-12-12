---
section: Fixed
---
- `bin/test` on macOS ran the build lane a second time beside the other
  lanes (macOS's sed has no `\b`, so `build` stayed in the parallel list),
  regenerating the trees the rs and java lanes were reading: their
  occasional "No such file or directory" failures. It now runs once.
