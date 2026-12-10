import CorpusHard.Scheduler.Shifts
import Corpus.Enc

/-! Lean's results for the Shifts program (hard corpus): the greedy shift
assignment, unfilled and clashing shifts, hours left per person, and the skill
gap. Inputs are chosen by the author: two overlapping shifts for one nurse, a
shift no one can take (wrong skill), a shift that exceeds the capacity, an
adjacent pair (ends at 16, starts at 16: no overlap), an empty roster, and a
hand-made overlap. Expected results are Lean's own values (`Corpus.enc`). -/

def shiftsA : List (String × String × Nat × Nat × Nat) :=
  [("s1", "nurse", 8, 8, 16), ("s2", "nurse", 8, 12, 20), ("s3", "driver", 4, 0, 4), ("s4", "cook", 6, 6, 12)]

def shiftsAdjacent : List (String × String × Nat × Nat × Nat) :=
  [("a1", "nurse", 8, 8, 16), ("a2", "nurse", 8, 16, 24)]

def shiftsOverCapacity : List (String × String × Nat × Nat × Nat) :=
  [("o1", "driver", 10, 0, 10), ("o2", "driver", 10, 12, 22), ("o3", "driver", 4, 2, 6)]

def shiftsEmpty : List (String × String × Nat × Nat × Nat) := []

def staffA : List (String × String × Nat) :=
  [("ann", "nurse", 16), ("bob", "nurse", 8), ("cy", "driver", 4)]

def staffOne : List (String × String × Nat) := [("dee", "nurse", 6)]

def staffEmpty : List (String × String × Nat) := []

def shiftSets : List (List (String × String × Nat × Nat × Nat)) :=
  [shiftsA, shiftsAdjacent, shiftsOverCapacity, shiftsEmpty]

def staffSets : List (List (String × String × Nat)) := [staffA, staffOne, staffEmpty]

def pairs : List (List (String × String × Nat × Nat × Nat) × List (String × String × Nat)) :=
  shiftSets.flatMap fun ss => staffSets.map fun st => (ss, st)

def casesAssign : List Lean.Json :=
  pairs.map fun (ss, st) => Corpus.case [Corpus.enc ss, Corpus.enc st] (Corpus.enc (Shifts.assign ss st))

def casesUnfilled : List Lean.Json :=
  pairs.map fun (ss, st) => Corpus.case [Corpus.enc ss, Corpus.enc st] (Corpus.enc (Shifts.unfilled ss st))

def casesConflicts : List Lean.Json :=
  pairs.map fun (ss, st) => Corpus.case [Corpus.enc ss, Corpus.enc st] (Corpus.enc (Shifts.conflicts ss st))

def casesLoads : List Lean.Json :=
  pairs.map fun (ss, st) => Corpus.case [Corpus.enc ss, Corpus.enc st] (Corpus.enc (Shifts.loads ss st))

def casesPeopleWorking : List Lean.Json :=
  pairs.map fun (ss, st) => Corpus.case [Corpus.enc ss, Corpus.enc st] (Corpus.enc (Shifts.peopleWorking ss st))

def casesAnyOverlap : List Lean.Json :=
  shiftSets.map fun ss => Corpus.case [Corpus.enc ss] (Corpus.enc (Shifts.anyOverlap ss))

def casesUnfilledHours : List Lean.Json :=
  pairs.map fun (ss, st) => Corpus.case [Corpus.enc ss, Corpus.enc st] (Corpus.enc (Shifts.unfilledHours ss st))

def casesFillPercent : List Lean.Json :=
  pairs.map fun (ss, st) => Corpus.case [Corpus.enc ss, Corpus.enc st] (Corpus.enc (Shifts.fillPercent ss st))

def casesSkillGap : List Lean.Json :=
  pairs.map fun (ss, st) => Corpus.case [Corpus.enc ss, Corpus.enc st] (Corpus.enc (Shifts.skillGap ss st))

def main : IO Unit :=
  IO.println (Lean.Json.mkObj [
    ("Shifts.assign", Lean.Json.arr casesAssign.toArray),
    ("Shifts.unfilled", Lean.Json.arr casesUnfilled.toArray),
    ("Shifts.conflicts", Lean.Json.arr casesConflicts.toArray),
    ("Shifts.loads", Lean.Json.arr casesLoads.toArray),
    ("Shifts.peopleWorking", Lean.Json.arr casesPeopleWorking.toArray),
    ("Shifts.anyOverlap", Lean.Json.arr casesAnyOverlap.toArray),
    ("Shifts.unfilledHours", Lean.Json.arr casesUnfilledHours.toArray),
    ("Shifts.fillPercent", Lean.Json.arr casesFillPercent.toArray),
    ("Shifts.skillGap", Lean.Json.arr casesSkillGap.toArray)
  ]).compress
