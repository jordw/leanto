import CorpusHard.Workflow.Onboarding
import Corpus.Enc

/-! Lean's results for the Onboarding workflow (hard corpus): the retry backoff,
and the outcome of a whole run given the host's response codes (0 passed,
1 rejected, 2 unavailable, 3 timer fired, 4 account opened, 5 account refused,
6 welcomed). Runs chosen by the author: approval, a KYC refusal, an account
refusal, three unavailable provider answers (the attempt limit), a retry that
succeeds, a stray timer response, and an empty run. Expected results are Lean's own
values (`Corpus.enc`). -/

def runs : List (String × List Nat) :=
  [("A1", [0, 4, 6]), ("A2", [1]), ("A3", [0, 5]), ("A4", [2, 3, 2, 3, 2]),
   ("A5", [2, 3, 0, 4, 6]), ("A6", [3]), ("A7", [])]

def casesBackoffMs : List Lean.Json :=
  [0, 1, 2, 3].map fun n => Corpus.case [Corpus.enc n] (Corpus.enc (Onboarding.backoffMs n))

def casesRequestCount : List Lean.Json :=
  runs.map fun (id, cs) => Corpus.case [Corpus.enc id, Corpus.enc cs] (Corpus.enc (Onboarding.requestCount id cs))

def casesReachesBank : List Lean.Json :=
  runs.map fun (id, cs) => Corpus.case [Corpus.enc id, Corpus.enc cs] (Corpus.enc (Onboarding.reachesBank id cs))

def casesKycAttempts : List Lean.Json :=
  runs.map fun (id, cs) => Corpus.case [Corpus.enc id, Corpus.enc cs] (Corpus.enc (Onboarding.kycAttempts id cs))

def casesTotalBackoffMs : List Lean.Json :=
  runs.map fun (id, cs) => Corpus.case [Corpus.enc id, Corpus.enc cs] (Corpus.enc (Onboarding.totalBackoffMs id cs))

def casesOutcomeTag : List Lean.Json :=
  runs.map fun (id, cs) => Corpus.case [Corpus.enc id, Corpus.enc cs] (Corpus.enc (Onboarding.outcomeTag id cs))

def main : IO Unit :=
  IO.println (Lean.Json.mkObj [
    ("Onboarding.backoffMs", Lean.Json.arr casesBackoffMs.toArray),
    ("Onboarding.requestCount", Lean.Json.arr casesRequestCount.toArray),
    ("Onboarding.reachesBank", Lean.Json.arr casesReachesBank.toArray),
    ("Onboarding.kycAttempts", Lean.Json.arr casesKycAttempts.toArray),
    ("Onboarding.totalBackoffMs", Lean.Json.arr casesTotalBackoffMs.toArray),
    ("Onboarding.outcomeTag", Lean.Json.arr casesOutcomeTag.toArray)
  ]).compress
