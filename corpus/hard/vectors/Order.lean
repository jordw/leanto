import CorpusHard.Machine.Order
import Corpus.Enc

/-! Lean's results for the Order program (hard corpus): the order state
machine, replayed from event lists. Inputs are chosen by the author: the happy
path, a cancel before payment, a refund after shipping, a dispute, an event that
is not allowed in the state, an unknown event name, and the empty history.
Expected results are Lean's own values (`Corpus.enc`). -/

def states : List String :=
  ["draft", "placed", "paid", "packed", "shipped", "delivered", "cancelled", "refunded", "disputed", "bogus"]

def events : List String :=
  ["place", "pay", "pack", "ship", "deliver", "cancel", "refund", "dispute", "bogus"]

def histories : List (List String) :=
  [["place", "pay", "pack", "ship", "deliver"], ["place", "cancel", "pay"],
   ["place", "pay", "refund"], ["place", "pay", "ship", "refund", "pay"],
   ["place", "dispute", "refund"], ["bogus", "place"], []]

def casesReplay : List Lean.Json :=
  histories.map fun h => Corpus.case [Corpus.enc h] (Corpus.enc (Order.replay h))

def casesAuditLines : List Lean.Json :=
  histories.map fun h => Corpus.case [Corpus.enc h] (Corpus.enc (Order.auditLines h))

def casesRefusedCount : List Lean.Json :=
  histories.map fun h => Corpus.case [Corpus.enc h] (Corpus.enc (Order.refusedCount h))

def casesEndsTerminal : List Lean.Json :=
  histories.map fun h => Corpus.case [Corpus.enc h] (Corpus.enc (Order.endsTerminal h))

def casesAccepts : List Lean.Json :=
  (states.flatMap fun s => events.map fun e => (s, e)).map fun (s, e) =>
    Corpus.case [Corpus.enc s, Corpus.enc e] (Corpus.enc (Order.accepts s e))

def casesNext : List Lean.Json :=
  (states.flatMap fun s => events.map fun e => (s, e)).map fun (s, e) =>
    Corpus.case [Corpus.enc s, Corpus.enc e] (Corpus.enc (Order.next s e))

def casesIsTerminal : List Lean.Json :=
  states.map fun s => Corpus.case [Corpus.enc s] (Corpus.enc (Order.isTerminal s))

def casesOpenEvents : List Lean.Json :=
  states.map fun s => Corpus.case [Corpus.enc s] (Corpus.enc (Order.openEvents s))

def casesDisputeThenRefund : List Lean.Json :=
  states.map fun s => Corpus.case [Corpus.enc s] (Corpus.enc (Order.disputeThenRefund s))

def main : IO Unit :=
  IO.println (Lean.Json.mkObj [
    ("Order.replay", Lean.Json.arr casesReplay.toArray),
    ("Order.auditLines", Lean.Json.arr casesAuditLines.toArray),
    ("Order.refusedCount", Lean.Json.arr casesRefusedCount.toArray),
    ("Order.endsTerminal", Lean.Json.arr casesEndsTerminal.toArray),
    ("Order.accepts", Lean.Json.arr casesAccepts.toArray),
    ("Order.next", Lean.Json.arr casesNext.toArray),
    ("Order.isTerminal", Lean.Json.arr casesIsTerminal.toArray),
    ("Order.openEvents", Lean.Json.arr casesOpenEvents.toArray),
    ("Order.disputeThenRefund", Lean.Json.arr casesDisputeThenRefund.toArray)
  ]).compress
