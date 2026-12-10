import Leanto

/-! # Billing: the dunning schedule (hard corpus, program 3)

When an invoice is not paid, the account moves through stages: a reminder,
a final notice, a suspension, and, after failed retries, a cancellation.
Each day the billing job reports how many days an invoice is overdue, and
the payment system reports payments and retries. The stage only moves
forward: a later report never moves an account back, and a paid account
stays paid.

Business rules:

* Stage thresholds (days overdue): reminder at 30, final notice at 45,
  suspension at 60. A report of N days moves the account to the stage that
  N reaches, if it is later than the current stage.
* A suspended account is reinstated by a payment. A failed retry while
  suspended counts; the third failed retry cancels the account.
* A manual hold freezes the account (no change) until a payment arrives.
* Events are written as text by the billing job: `overdue:N`, `paid`,
  `retry-failed`, `retry-ok`, `hold`. Anything else is a malformed event,
  which is counted and skipped, never guessed at.

The audit trail is a list of lines, one per event, written by a `StateM`
computation, so the history a customer-care agent reads is exactly the
history the stage was computed from.
-/

namespace Dunning

/-- The stages of an account, in the order they can be reached. -/
inductive Stage where
  | current
  | reminded
  | finalNotice
  | suspended
  | cancelled
  | paid
  deriving DecidableEq, Repr

/-- A stage's name as it appears in statements. -/
def Stage.name : Stage → String
  | .current => "current"
  | .reminded => "reminded"
  | .finalNotice => "final-notice"
  | .suspended => "suspended"
  | .cancelled => "cancelled"
  | .paid => "paid"

/-- The rank of a stage, so that the stage only moves forward. -/
def Stage.rank : Stage → Nat
  | .current => 0
  | .reminded => 1
  | .finalNotice => 2
  | .suspended => 3
  | .cancelled => 4
  | .paid => 5

/-- An event from the billing job or the payment system. -/
inductive Event where
  | overdue (days : Nat)
  | paid
  | retryFailed
  | retryOk
  | hold
  deriving Repr

/-- The stage a number of overdue days reaches on its own. -/
def stageForDays (days : Nat) : Stage :=
  if days ≥ 60 then .suspended
  else if days ≥ 45 then .finalNotice
  else if days ≥ 30 then .reminded
  else .current

/-- The account: its stage and the failed retries so far. -/
structure Account where
  stage : Stage
  failedRetries : Nat
  deriving Repr

/-- Moves the account to `next` if that is later than its stage. -/
def advance (a : Account) (next : Stage) : Account :=
  if next.rank > a.stage.rank then { a with stage := next } else a

/-- The effect of one event on an account (pure: the trail is written by
`step`). -/
def apply (a : Account) : Event → Account
  | .overdue days =>
    if a.stage == .paid || a.stage == .cancelled || a.stage == .suspended && days < 60 then a
    else advance a (stageForDays days)
  | .paid => { a with stage := .paid, failedRetries := 0 }
  | .retryFailed =>
    if a.stage == .suspended then
      let n := a.failedRetries + 1
      if n ≥ 3 then { a with stage := .cancelled, failedRetries := n }
      else { a with failedRetries := n }
    else a
  | .retryOk =>
    if a.stage == .suspended then { a with stage := .current, failedRetries := 0 }
    else a
  | .hold => a

/-- The stage a number of overdue days puts an account in, by name. -/
@[leanto] def stageNameForDays (days : Nat) : String := (stageForDays days).name

/-- The day (counting from the due date) on which the account reaches the
next stage, given its current stage name. `none` for a terminal stage. -/
@[leanto] def nextStageDay (stage : String) : Option Nat :=
  match stage with
  | "current" => some 30
  | "reminded" => some 45
  | "final-notice" => some 60
  | _ => none

/-- Whether an account in a stage can still be reinstated by a payment. -/
@[leanto] def reinstatable (stage : String) : Bool :=
  stage == "suspended" || stage == "final-notice" || stage == "reminded"
    || stage == "current"

/-- Days from the due date to the cancellation, if the account is suspended
on `suspendedDay` and fails `retries` retries, one per `gap` days. -/
@[leanto] def cancelDay (suspendedDay gap retries : Nat) : Option Nat :=
  if retries == 0 then none else some (suspendedDay + gap * (retries - 1))

end Dunning
