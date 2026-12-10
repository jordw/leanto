---
section: Fixed
---
- `bin/verify-release`: with `PYPI_TRUSTED_PUBLISHING` enabled, a version
  missing from PyPI now fails instead of being skipped, and the files PyPI
  serves are checked against the release's `SHA256SUMS` before installing.
