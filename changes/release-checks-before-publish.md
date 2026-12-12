---
section: Changed
---
- Release: nothing is published before every check has passed. The release
  workflow now assembles the release's files and their SHA256SUMS, checks them
  (the crates.io upload body with `bin/crates-upload --dry-run`,
  `npm publish --dry-run` of the tarball, `mvn -f runtime/java/pom.xml package`
  on JDK 21 with Maven 3.6.3 or newer, as JitPack builds it, and the PyPI and
  RubyGems checks) and only then creates the GitHub release. The npm, PyPI,
  RubyGems and crates.io publishing jobs are unchanged (`tests/workflows/check_release_gates.py`).
