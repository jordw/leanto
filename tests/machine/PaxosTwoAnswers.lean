import Examples.PaxosTwoProposers

/-!
Lean's own answer for `tests/machine/paxos-two.sh`: `Machine.check` on the
two-proposer Paxos machine, printed raw. A compiled executable
(`paxos-two-answers`, dev/lakefile.toml): through the interpreter this
check takes minutes. The script compares the CLI's stdout with it.
-/

def main : IO Unit :=
  IO.print ((Examples.PaxosTwoProposers.paxosTwoProposersAgreement.check
    "Examples.PaxosTwoProposers.paxosTwoProposersAgreement").text)
