---
section: Fixed
---
- `bin/test`: a generation job that produces no output tree now fails the
  build lane naming the job, instead of passing it and surfacing in the
  java lane as `find: .../gen/javatv: No such file or directory`; lanes
  reading build-lane trees name their producer when the tree is missing
  (tests/genrun/run.sh).
