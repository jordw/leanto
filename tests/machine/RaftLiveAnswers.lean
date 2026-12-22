import Examples.RaftMachineLive

/-!
Lean's own answers for `tests/machine/raftlive.sh`: `Machine.check` on both
Raft liveness machines, printed raw (the same search and certificate
re-checks `leanto check` runs), a verdict line per machine, and the number
of reachable `uncontested` trigger states. The script compares the CLI's
stdout with the checks' text (the sections between the markers) and
derives the exit code from the verdicts.
-/

def main : IO Unit := do
  let eventually := Examples.RaftMachineLive.raftLeaderEventually.check
    "Examples.RaftMachineLive.raftLeaderEventually"
  let uncontested := Examples.RaftMachineLive.raftLeaderUncontested.check
    "Examples.RaftMachineLive.raftLeaderUncontested"
  IO.println "== eventually =="
  IO.print eventually.text
  IO.println s!"eventually ok={eventually.ok} inconclusive={eventually.inconclusive}"
  IO.println "== uncontested =="
  IO.print uncontested.text
  IO.println s!"uncontested ok={uncontested.ok} inconclusive={uncontested.inconclusive}"
  IO.println s!"uncontestedReachableCount {Examples.RaftMachineLive.uncontestedReachableCount}"
