import tests.fixtures.machine.MachineMutex

/-!
# Liveness: Lean's own answers for `tests/machine/live.sh`

Each `#eval` is `Machine.check` (the search, the certificates, the
liveness check) run by Lean itself and printed raw; the script compares
`leanto check`'s stdout with the section below each marker.
-/

#eval do
  IO.println "== unfair =="
  IO.println (Fixtures.MachineMutex.mutexUnfair.check "Fixtures.MachineMutex.mutexUnfair").text
  IO.println "== fair =="
  IO.println (Fixtures.MachineMutex.mutexFair.check "Fixtures.MachineMutex.mutexFair").text
  IO.println "== halffair =="
  IO.println (Fixtures.MachineMutex.mutexHalfFair.check "Fixtures.MachineMutex.mutexHalfFair").text
