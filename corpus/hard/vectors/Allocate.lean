import CorpusHard.Money.Allocate
import Corpus.Enc

/-! Lean's results for the Allocate program (hard corpus): splitting an amount
by weights with the largest-remainder method. Inputs are chosen by the author:
an exact split (100 over 1:1:2), a remainder that must go to one party (10 over
1:1:1), ties on the remainder (the earlier party wins the spare cent), a zero
total, zero weights, a zero weight sum, an empty weight list, a single party, and
a large total. Expected results are Lean's own values (`Corpus.enc`). -/

def cases : List (Nat × List Nat) :=
  [(100, [1, 1, 2]), (10, [1, 1, 1]), (7, [1, 1, 1]), (1, [1, 1]), (0, [3, 1]),
   (5, [0, 2]), (5, [0, 0]), (5, []), (9, [4]), (1000000007, [3, 5, 7, 11]), (99, [2, 1])]

def casesSplit : List Lean.Json :=
  cases.map fun (t, ws) => Corpus.case [Corpus.enc t, Corpus.enc ws] (Corpus.enc (Allocate.split t ws))

def namedCases : List (Nat × List (String × Nat)) :=
  [(100, [("ann", 1), ("bob", 1), ("cy", 2)]), (10, [("x", 1), ("y", 1), ("z", 1)]), (7, [("solo", 5)]), (5, [])]

def casesSplitNamed : List Lean.Json :=
  namedCases.map fun (t, ps) => Corpus.case [Corpus.enc t, Corpus.enc ps] (Corpus.enc (Allocate.splitNamed t ps))

def casesSumsToTotal : List Lean.Json :=
  cases.map fun (t, ws) => Corpus.case [Corpus.enc t, Corpus.enc ws] (Corpus.enc (Allocate.sumsToTotal t ws))

def casesSpareCents : List Lean.Json :=
  cases.map fun (t, ws) => Corpus.case [Corpus.enc t, Corpus.enc ws] (Corpus.enc (Allocate.spareCents t ws))

def casesExtraRecipients : List Lean.Json :=
  cases.map fun (t, ws) => Corpus.case [Corpus.enc t, Corpus.enc ws] (Corpus.enc (Allocate.extraRecipients t ws))

def casesShareBp : List Lean.Json :=
  ([([1, 1, 2], 0), ([1, 1, 2], 2), ([1, 1, 2], 3), ([0, 0], 0), ([], 0), ([3, 1], 1)] : List (List Nat × Nat)).map fun (ws, i) =>
    Corpus.case [Corpus.enc ws, Corpus.enc i] (Corpus.enc (Allocate.shareBp ws i))

def casesSharesBp : List Lean.Json :=
  [[1, 1, 2], [0, 0], [], [3, 1, 1]].map fun ws => Corpus.case [Corpus.enc ws] (Corpus.enc (Allocate.sharesBp ws))

def casesLargestPart : List Lean.Json :=
  cases.map fun (t, ws) => Corpus.case [Corpus.enc t, Corpus.enc ws] (Corpus.enc (Allocate.largestPart t ws))

def casesSmallestPart : List Lean.Json :=
  cases.map fun (t, ws) => Corpus.case [Corpus.enc t, Corpus.enc ws] (Corpus.enc (Allocate.smallestPart t ws))

def casesSpread : List Lean.Json :=
  cases.map fun (t, ws) => Corpus.case [Corpus.enc t, Corpus.enc ws] (Corpus.enc (Allocate.spread t ws))

def casesEqual : List Lean.Json :=
  ([(10, 3), (9, 3), (0, 2), (5, 0), (1000000007, 7)] : List (Nat × Nat)).map fun (t, n) =>
    Corpus.case [Corpus.enc t, Corpus.enc n] (Corpus.enc (Allocate.equal t n))

def main : IO Unit :=
  IO.println (Lean.Json.mkObj [
    ("Allocate.split", Lean.Json.arr casesSplit.toArray),
    ("Allocate.splitNamed", Lean.Json.arr casesSplitNamed.toArray),
    ("Allocate.sumsToTotal", Lean.Json.arr casesSumsToTotal.toArray),
    ("Allocate.spareCents", Lean.Json.arr casesSpareCents.toArray),
    ("Allocate.extraRecipients", Lean.Json.arr casesExtraRecipients.toArray),
    ("Allocate.shareBp", Lean.Json.arr casesShareBp.toArray),
    ("Allocate.sharesBp", Lean.Json.arr casesSharesBp.toArray),
    ("Allocate.largestPart", Lean.Json.arr casesLargestPart.toArray),
    ("Allocate.smallestPart", Lean.Json.arr casesSmallestPart.toArray),
    ("Allocate.spread", Lean.Json.arr casesSpread.toArray),
    ("Allocate.equal", Lean.Json.arr casesEqual.toArray)
  ]).compress
