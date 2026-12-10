import CorpusHard.Text.Config
import CorpusHard.Text.ConfigRanges
import Corpus.Enc

/-! Lean's results for the Config and ConfigRanges programs (hard corpus): the INI
file scanner (problems, sections, keys, values) and the numeric range checks
(worker count, timeouts). Inputs are chosen by the author: a well-formed file, a
file with a key before any section, a duplicate key, a value with spaces and
quotes, a missing section, a value at the range edges (workers 1 and 64, out of
range 65), a non-numeric value, and an empty file. Expected results are Lean's own
values (`Corpus.enc`). -/

def good : String :=
  "[pool]\nworkers = 8\nqueue = 100\n[http]\ntimeout_seconds = 30\nretries = 3\n[cache]\nttl_minutes = 60\n"

def orphanKey : String := "workers = 8\n[pool]\nworkers = 2\n"

def duplicate : String := "[pool]\nworkers = 8\nworkers = 9\n"

def quoted : String := "[http]\nname = \"front door\"\nretries = 0\n"

def edges : String := "[pool]\nworkers = 64\nqueue = 0\n[http]\ntimeout_seconds = 1\n"

def tooMany : String := "[pool]\nworkers = 65\n"

def notNumber : String := "[pool]\nworkers = eight\nqueue = 10x\n"

def empty : String := ""

def texts : List String := [good, orphanKey, duplicate, quoted, edges, tooMany, notNumber, empty]

def casesProblems : List Lean.Json :=
  texts.map fun t => Corpus.case [Corpus.enc t] (Corpus.enc (Config.problems t))

def casesWellFormed : List Lean.Json :=
  texts.map fun t => Corpus.case [Corpus.enc t] (Corpus.enc (Config.wellFormed t))

def casesSectionCount : List Lean.Json :=
  texts.map fun t => Corpus.case [Corpus.enc t] (Corpus.enc (Config.sectionCount t))

def keyPairs : List (String × String) :=
  [("pool", "workers"), ("http", "name"), ("http", "retries"), ("cache", "ttl_minutes"), ("nope", "x")]

def casesValueOf : List Lean.Json :=
  (texts.flatMap fun t => keyPairs.map fun p => (t, p)).map fun (t, (s, k)) =>
    Corpus.case [Corpus.enc t, Corpus.enc s, Corpus.enc k] (Corpus.enc (Config.valueOf t s k))

def casesKeysOf : List Lean.Json :=
  (texts.flatMap fun t => ["pool", "http", "missing"].map fun s => (t, s)).map fun (t, s) =>
    Corpus.case [Corpus.enc t, Corpus.enc s] (Corpus.enc (Config.keysOf t s))

def casesHasKey : List Lean.Json :=
  (texts.flatMap fun t => keyPairs.map fun p => (t, p)).map fun (t, (s, k)) =>
    Corpus.case [Corpus.enc t, Corpus.enc s, Corpus.enc k] (Corpus.enc (Config.hasKey t s k))

def casesSectionNames : List Lean.Json :=
  texts.map fun t => Corpus.case [Corpus.enc t] (Corpus.enc (Config.sectionNames t))

def casesNonEmptyValue : List Lean.Json :=
  (texts.flatMap fun t => keyPairs.map fun p => (t, p)).map fun (t, (s, k)) =>
    Corpus.case [Corpus.enc t, Corpus.enc s, Corpus.enc k] (Corpus.enc (Config.nonEmptyValue t s k))

def casesStartsWithGeneral : List Lean.Json :=
  texts.map fun t => Corpus.case [Corpus.enc t] (Corpus.enc (Config.startsWithGeneral t))

def casesRangeProblems : List Lean.Json :=
  texts.map fun t => Corpus.case [Corpus.enc t] (Corpus.enc (ConfigRanges.rangeProblems t))

def casesRangesOk : List Lean.Json :=
  texts.map fun t => Corpus.case [Corpus.enc t] (Corpus.enc (ConfigRanges.rangesOk t))

def casesNumericValue : List Lean.Json :=
  (texts.flatMap fun t => keyPairs.map fun p => (t, p)).map fun (t, (s, k)) =>
    Corpus.case [Corpus.enc t, Corpus.enc s, Corpus.enc k] (Corpus.enc (ConfigRanges.numericValue t s k))

def casesWorkerCount : List Lean.Json :=
  texts.map fun t => Corpus.case [Corpus.enc t] (Corpus.enc (ConfigRanges.workerCount t))

def casesWorstCaseSeconds : List Lean.Json :=
  texts.map fun t => Corpus.case [Corpus.enc t] (Corpus.enc (ConfigRanges.worstCaseSeconds t))

def main : IO Unit :=
  IO.println (Lean.Json.mkObj [
    ("Config.problems", Lean.Json.arr casesProblems.toArray),
    ("Config.wellFormed", Lean.Json.arr casesWellFormed.toArray),
    ("Config.sectionCount", Lean.Json.arr casesSectionCount.toArray),
    ("Config.valueOf", Lean.Json.arr casesValueOf.toArray),
    ("Config.keysOf", Lean.Json.arr casesKeysOf.toArray),
    ("Config.hasKey", Lean.Json.arr casesHasKey.toArray),
    ("Config.sectionNames", Lean.Json.arr casesSectionNames.toArray),
    ("Config.nonEmptyValue", Lean.Json.arr casesNonEmptyValue.toArray),
    ("Config.startsWithGeneral", Lean.Json.arr casesStartsWithGeneral.toArray),
    ("ConfigRanges.rangeProblems", Lean.Json.arr casesRangeProblems.toArray),
    ("ConfigRanges.rangesOk", Lean.Json.arr casesRangesOk.toArray),
    ("ConfigRanges.numericValue", Lean.Json.arr casesNumericValue.toArray),
    ("ConfigRanges.workerCount", Lean.Json.arr casesWorkerCount.toArray),
    ("ConfigRanges.worstCaseSeconds", Lean.Json.arr casesWorstCaseSeconds.toArray)
  ]).compress
