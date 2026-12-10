import CorpusHard.Machine.Ticket
import Corpus.Enc

/-! Lean's results for the Ticket program (hard corpus): the SLA targets per
priority, the response and resolution deadlines, and the escalation level names.
Inputs are chosen by the author: each priority, an unknown priority, a ticket
opened and answered exactly on its deadline, one minute late, a ticket still open,
and zero breaches. Expected results are Lean's own values (`Corpus.enc`). -/

def priorities : List String := ["low", "normal", "high", "critical", "urgent", ""]

def casesResponseTarget : List Lean.Json :=
  priorities.map fun p => Corpus.case [Corpus.enc p] (Corpus.enc (Ticket.responseTarget p))

def casesResolveTarget : List Lean.Json :=
  priorities.map fun p => Corpus.case [Corpus.enc p] (Corpus.enc (Ticket.resolveTarget p))

def casesResponseOverdue : List Lean.Json :=
  (priorities.flatMap fun p => [(0, 0), (0, 1), (0, 1000000), (500, 500), (500, 40)].map fun (o, n) => (p, o, n)).map fun (p, o, n) =>
    Corpus.case [Corpus.enc p, Corpus.enc o, Corpus.enc n] (Corpus.enc (Ticket.responseOverdue p o n))

def casesResolutionDue : List Lean.Json :=
  (priorities.flatMap fun p => [0, 60, 1440].map fun o => (p, o)).map fun (p, o) =>
    Corpus.case [Corpus.enc p, Corpus.enc o] (Corpus.enc (Ticket.resolutionDue p o))

def casesClosesAt : List Lean.Json :=
  [0, 1, 1440, 99999].map fun t => Corpus.case [Corpus.enc t] (Corpus.enc (Ticket.closesAt t))

def casesLevelName : List Lean.Json :=
  [0, 1, 2, 3, 10].map fun b => Corpus.case [Corpus.enc b] (Corpus.enc (Ticket.levelName b))

def main : IO Unit :=
  IO.println (Lean.Json.mkObj [
    ("Ticket.responseTarget", Lean.Json.arr casesResponseTarget.toArray),
    ("Ticket.resolveTarget", Lean.Json.arr casesResolveTarget.toArray),
    ("Ticket.responseOverdue", Lean.Json.arr casesResponseOverdue.toArray),
    ("Ticket.resolutionDue", Lean.Json.arr casesResolutionDue.toArray),
    ("Ticket.closesAt", Lean.Json.arr casesClosesAt.toArray),
    ("Ticket.levelName", Lean.Json.arr casesLevelName.toArray)
  ]).compress
