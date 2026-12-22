import Examples.PaxosSymmetric

/-!
Lean's own answers for `tests/machine/paxos-sym.sh`: `Machine.check` on the
symmetry-reduced Paxos machine, on the same machine without the reduction,
and on the two-proposer "own value" mutant, printed raw. The script compares
the CLI's stdout with them and the state counts with each other.
-/

open Examples.PaxosSymmetric in
def main : IO Unit := do
  let sym := paxosSym31.check "Examples.PaxosSymmetric.paxosSym31" (proofChecked := true)
  let plain := paxosPlain31.check "plain"
  let mut_ := paxosTwoProposersOwnValue.check "Examples.PaxosSymmetric.paxosTwoProposersOwnValue"
  IO.println "== sym =="
  IO.print sym.text
  IO.println "== mutant =="
  IO.print mut_.text
  IO.println "== counts =="
  IO.println s!"sym={sym.states} plain={plain.states} symOk={sym.ok} plainOk={plain.ok} mutantOk={mut_.ok}"
