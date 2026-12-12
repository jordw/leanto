---
section: Fixed
---
- `bin/test`: a lane could find a vector missing while the vectors were being
  regenerated (the rs lane reads `tests/vectors/semver.json`, and after a
  version bump every vector was deleted before the run rewrote it). The vectors
  are now rewritten in place, one file at a time, and a stale vector is removed
  only once the new ones are there (`tests/genrun/run.sh`, "vectorfresh").
