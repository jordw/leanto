import CorpusHard.Workflow.DispatchRules
import Corpus.Enc

/-! Lean's results for the Dispatch program (hard corpus): the carrier and
service rules the dispatch workflow asks for. The workflow itself takes a parcel
record, which the vector program cannot encode, so its entries are measured
without Lean results (see the manifest). Inputs are chosen by the author: the
band edges (2000 g, 30000 g), express above and below the band, the fallback
carrier, unknown carriers, and an express parcel's approval wait. Expected results
are Lean's own values (`Corpus.enc`). -/

def weights : List Nat := [0, 1, 2000, 2001, 30000, 30001, 99999]

def casesCarrierFor : List Lean.Json :=
  (weights.flatMap fun w => [false, true].map fun e => (w, e)).map fun (w, e) =>
    Corpus.case [Corpus.enc w, Corpus.enc e] (Corpus.enc (DispatchRules.carrierFor w e))

def carriers : List String :=
  ["express", "courier", "parcel-post", "freight", "freight-express", "fallback", ""]

def casesPromiseHours : List Lean.Json :=
  carriers.map fun c => Corpus.case [Corpus.enc c] (Corpus.enc (DispatchRules.promiseHours c))

def casesNeedsApproval : List Lean.Json :=
  [false, true].map fun e => Corpus.case [Corpus.enc e] (Corpus.enc (DispatchRules.needsApproval e))

def casesIsFallback : List Lean.Json :=
  ([(1000, false, "parcel-post"), (1000, false, "courier"), (5000, true, "parcel-post"), (40000, false, "parcel-post")] :
    List (Nat × Bool × String)).map fun (w, e, c) =>
    Corpus.case [Corpus.enc w, Corpus.enc e, Corpus.enc c] (Corpus.enc (DispatchRules.isFallback w e c))

def casesDeadlineHours : List Lean.Json :=
  (carriers.flatMap fun c => [false, true].map fun e => (c, e)).map fun (c, e) =>
    Corpus.case [Corpus.enc c, Corpus.enc e] (Corpus.enc (DispatchRules.deadlineHours c e))

def casesAccepts : List Lean.Json :=
  (carriers.flatMap fun c => [0, 2000, 2001, 30000, 30001].map fun w => (c, w)).map fun (c, w) =>
    Corpus.case [Corpus.enc c, Corpus.enc w] (Corpus.enc (DispatchRules.accepts c w))

def casesBookingOk : List Lean.Json :=
  (weights.flatMap fun w => [false, true].map fun e => (w, e)).map fun (w, e) =>
    Corpus.case [Corpus.enc w, Corpus.enc e] (Corpus.enc (DispatchRules.bookingOk w e))

def casesFallbackCarrier : List Lean.Json := [Corpus.case [] (Corpus.enc DispatchRules.fallbackCarrier)]

def casesApprovalHours : List Lean.Json := [Corpus.case [] (Corpus.enc DispatchRules.approvalHours)]

def main : IO Unit :=
  IO.println (Lean.Json.mkObj [
    ("DispatchRules.carrierFor", Lean.Json.arr casesCarrierFor.toArray),
    ("DispatchRules.promiseHours", Lean.Json.arr casesPromiseHours.toArray),
    ("DispatchRules.needsApproval", Lean.Json.arr casesNeedsApproval.toArray),
    ("DispatchRules.isFallback", Lean.Json.arr casesIsFallback.toArray),
    ("DispatchRules.deadlineHours", Lean.Json.arr casesDeadlineHours.toArray),
    ("DispatchRules.accepts", Lean.Json.arr casesAccepts.toArray),
    ("DispatchRules.bookingOk", Lean.Json.arr casesBookingOk.toArray),
    ("DispatchRules.fallbackCarrier", Lean.Json.arr casesFallbackCarrier.toArray),
    ("DispatchRules.approvalHours", Lean.Json.arr casesApprovalHours.toArray)
  ]).compress
