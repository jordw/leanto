---
section: Fixed
---
- Ruby, Python, Java and Go: a map version that host code keeps no longer
  keeps every later update alive (400,000 updates with version 0 kept held
  29–99 MB, now under 0.03 MB). As in TypeScript, an update copies the map
  once its line's undo notes outnumber 2n + 16 (amortized O(1)). Single-key
  inserts on the newest version are faster than before (Ruby 17%, Python
  9%, Java 6%, Go 5%), and Go map reads 19%.
