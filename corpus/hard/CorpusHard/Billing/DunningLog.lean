import Leanto
import CorpusHard.Billing.Dunning

/-! # Billing: the dunning audit trail (hard corpus, program 3, second module)

The stage rules are in `CorpusHard.Billing.Dunning`. This module is the
billing job's log: it reads the event text the job writes, runs the events
through the account with a `StateM`, and produces the trail a customer-care
agent reads. It is a separate module because it uses constructs leanto does
not yet lower (`String.toNat?` and `StateM` loops, see the report); a
refusal in a module refuses the whole module, so the stage rules are kept
apart from it.

The audit trail is a list of lines, one per event, so the history an agent
reads is exactly the history the stage is computed from. -/

namespace Dunning

open Dunning

/-- Parses the text the billing job writes. `none` for anything else. -/
def Event.ofText (s : String) : Option Event :=
  if s == "paid" then some .paid
  else if s == "retry-failed" then some .retryFailed
  else if s == "retry-ok" then some .retryOk
  else if s == "hold" then some .hold
  else if s.startsWith "overdue:" then (s.drop 8).toNat?.map .overdue
  else none


/-- The audit line for an event applied to an account. -/
def auditLine (before after : Account) (raw : String) : String :=
  if before.stage == after.stage && before.failedRetries == after.failedRetries
  then s!"{raw}: no change ({before.stage.name})"
  else s!"{raw}: {before.stage.name} -> {after.stage.name}"

/-- One event: the account's new state, and a line for the trail. A malformed
event leaves the account as it is and says so. -/
def step (raw : String) : StateM (Account × List String) Unit := do
  let (a, trail) ← get
  match Event.ofText raw with
  | none => set (a, trail ++ [s!"{raw}: malformed, skipped"])
  | some e =>
    let a' := apply a e
    set (a', trail ++ [auditLine a a' raw])

/-- Runs the events in order, starting from a current account. -/
def run (events : List String) : StateM (Account × List String) Unit :=
  events.forM step

/-- The final stage name after the events. -/
@[leanto] def stageAfter (events : List String) : String :=
  let ((), (a, _)) := (run events).run ({ stage := .current, failedRetries := 0 }, [])
  a.stage.name

/-- The audit trail for the events, one line each. -/
@[leanto] def audit (events : List String) : List String :=
  let ((), (_, trail)) := (run events).run ({ stage := .current, failedRetries := 0 }, [])
  trail

/-- How many events were malformed. -/
@[leanto] def malformedCount (events : List String) : Nat :=
  (events.filter (fun e => (Event.ofText e).isNone)).length


end Dunning
