import tests.fixtures.machine.MachineCounter
import tests.fixtures.machine.MachineBuggy
import tests.fixtures.machine.MachineMutex
import tests.fixtures.machine.MachineSym
import Examples.RaftMachine

/-!
# Parallel check: Lean's own answers for `tests/machine/parallel.sh`

The parallel search (`Machine.bfsPar`) against the sequential one
(`Machine.bfs`) on the same machines: visited order, transition count,
first failure and every parent pointer must agree; likewise the
symmetry audit's first violation, parallel against sequential, on the
quotient searches. Then full `Machine.check` texts (liveness and
symmetry-reduced paths included), which the script diffs between
`LEANTO_THREADS=1` and the default worker count. Every verdict here is
computed by Lean; nothing is typed by hand.
-/

open Leanto

/-- Field-wise equality of two search results (discovery order, count,
first failure, and every parent pointer). -/
def resultEq {σ ι : Type} [BEq σ] [BEq ι] [Hashable σ]
    (r1 r2 : Machine.Result σ ι) : Bool :=
  r1.visitedList == r2.visitedList && r1.transitions == r2.transitions &&
  r1.failure == r2.failure &&
  r1.visitedList.all fun s => r1.parent[s]? == r2.parent[s]?

def cmpBfs {σ ι : Type} [BEq σ] [BEq ι] [Hashable σ] (name : String)
    (m : Machine σ ι) : IO Unit := do
  let r := m.bfs
  IO.println s!"bfs {name}: eq={resultEq r m.bfsPar} states={r.visitedList.length} transitions={r.transitions} failed={r.failure.isSome}"

def cmpAudit {σ ι : Type} [BEq σ] [BEq ι] [Hashable σ] (name : String)
    (m : Machine σ ι) (c : σ → σ) : IO Unit := do
  let q := m.quotientBy c
  let visited := q.bfs.visitedList
  IO.println s!"audit {name}: eq={m.auditSymmetry c visited == m.auditSymmetryPar c visited}"

def main : IO Unit := do
  cmpBfs "counter" Fixtures.MachineCounter.counter
  cmpBfs "buggy" Fixtures.MachineBuggy.buggy
  cmpBfs "mutexFair" Fixtures.MachineMutex.mutexFair
  cmpBfs "symGoodPlain" Fixtures.MachineSym.symGoodPlain
  cmpBfs "symGoodQuotient" (Fixtures.MachineSym.symGood.quotientBy Fixtures.MachineSym.canon)
  cmpBfs "symWrongQuotient" (Fixtures.MachineSym.symWrong.quotientBy Fixtures.MachineSym.canon)
  cmpBfs "raftElection" Examples.RaftMachine.raftElection
  cmpAudit "symGood" Fixtures.MachineSym.symGood Fixtures.MachineSym.canon
  cmpAudit "symBuggy" Fixtures.MachineSym.symBuggy Fixtures.MachineSym.canon
  cmpAudit "symWrong" Fixtures.MachineSym.symWrong Fixtures.MachineSym.canon
  IO.println "== mutexFair check =="
  IO.print (Fixtures.MachineMutex.mutexFair.check "Fixtures.MachineMutex.mutexFair").text
  IO.println "== symGood check =="
  IO.print (Fixtures.MachineSym.symGood.check "Fixtures.MachineSym.symGood").text
  IO.println "== symWrong check =="
  IO.print (Fixtures.MachineSym.symWrong.check "Fixtures.MachineSym.symWrong").text
  IO.println "== buggy check =="
  IO.print (Fixtures.MachineBuggy.buggy.check "Fixtures.MachineBuggy.buggy").text
