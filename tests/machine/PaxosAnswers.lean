import Examples.PaxosMachine

/-!
Lean's own answer for `tests/machine/paxos.sh`: `Machine.check` on the Paxos
machine, printed raw (the same search and certificate re-checks
`leanto check` runs). The script compares the CLI's stdout with it.
-/

#eval IO.print (Examples.PaxosMachine.paxosAgreement.check "Examples.PaxosMachine.paxosAgreement").text
