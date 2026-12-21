import tests.fixtures.machine.MachineStrong

/-!
# Strong fairness: Lean's own answers for `tests/machine/strong.sh`

Each `#eval` is `Machine.check` (the search, the certificates, the
liveness check) run by Lean itself and printed raw; the script compares
`leanto check`'s stdout with the section below each marker.
-/

#eval do
  IO.println "== weak =="
  IO.println (Fixtures.MachineStrong.lockWeak.check "Fixtures.MachineStrong.lockWeak").text
  IO.println "== strong =="
  IO.println (Fixtures.MachineStrong.lockStrong.check "Fixtures.MachineStrong.lockStrong").text
  IO.println "== mixed =="
  IO.println (Fixtures.MachineStrong.lockMixed.check "Fixtures.MachineStrong.lockMixed").text
  IO.println "== strongf1 =="
  IO.println (Fixtures.MachineStrong.lockStrongF1.check "Fixtures.MachineStrong.lockStrongF1").text
  IO.println "== strongf2 =="
  IO.println (Fixtures.MachineStrong.lockStrongF2.check "Fixtures.MachineStrong.lockStrongF2").text
