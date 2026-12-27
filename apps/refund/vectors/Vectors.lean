import Refund

/-!
# The refund workflow's vectors: Lean's own runs

`lake env lean --run vectors/Vectors.lean > vectors/refund.json` (run.sh).
Each vector is a trace (`Leanto.Workflow.Trace`): an input, and every step the workflow
takes when the host gives it these responses. The hosts' conformance tests
(check/) feed the same responses to the generated code and must get the
same steps.

Named scenarios first, then runs against a seeded random world that mostly
answers each request with a response of the right kind (and sometimes with
the wrong kind).
-/

open Leanto Refund

def pay : Payment := { id := "pay_1", customer := "cus_1", amountCents := 5000, refundedCents := 1000 }
def req (cents : Nat) : RefundRequest :=
  { refundId := "re_1", paymentId := "pay_1", amountCents := cents, reason := "damaged" }

def scenarios : List (RefundRequest × List Response) := [
  -- refunded on the first attempt
  (req 2500, [.payment (some pay), .provider (.accepted "pr_9"), .recorded, .notified]),
  -- everything that is left
  (req 4000, [.payment (some pay), .provider (.accepted "pr_9"), .recorded, .notified]),
  (req 0, []),
  (req 2500, [.payment none]),
  -- more than is left
  (req 4001, [.payment (some pay)]),
  (req 2500, [.payment (some { pay with id := "pay_2" })]),
  -- retried twice, then refunded
  (req 2500, [.payment (some pay), .provider .unavailable, .timerFired, .provider .unavailable,
    .timerFired, .provider (.accepted "pr_9"), .recorded, .notified]),
  -- unavailable every time: after three attempts it isn't known whether one refunded
  (req 2500, [.payment (some pay), .provider .unavailable, .timerFired, .provider .unavailable,
    .timerFired, .provider .unavailable, .notified]),
  (req 2500, [.payment (some pay), .provider (.declined "card expired"), .notified]),
  -- declined, but only after a call whose answer was lost
  (req 2500, [.payment (some pay), .provider .unavailable, .timerFired, .provider (.declined "no such key"), .notified]),
  -- refunded, but the host doesn't say that it was recorded
  (req 2500, [.payment (some pay), .provider (.accepted "pr_9"), .notified]),
  -- the host answers with the wrong kind of response
  (req 2500, [.payment (some pay), .timerFired]),
  -- still running: the timer has not fired yet
  (req 2500, [.payment (some pay), .provider .unavailable])
]

/-- A small linear congruential generator: the same numbers every run. -/
def next (seed : Nat) : Nat := (seed * 1103515245 + 12345) % 2147483648

def pick (seed : Nat) (xs : List α) [Inhabited α] : α := xs[(seed / 65536) % xs.length]!

/-- A plausible answer to `q`, now and then of the wrong kind. -/
def answer (seed : Nat) (q : Request) : Response :=
  if (seed / 65536) % 17 == 0 then pick (next seed) [.recorded, .timerFired, .notified]
  else match q with
  | .loadPayment id => pick seed [.payment (some { pay with id }), .payment (some { pay with id }),
      .payment (some { pay with id }), .payment (some { pay with id, refundedCents := 4900 }), .payment none]
  | .providerRefund .. => pick seed [.provider (.accepted "pr_7"), .provider .unavailable, .provider .unavailable,
      .provider (.declined "fraud suspected")]
  | .sleep _ => .timerFired
  | .recordRefund .. => .recorded
  | .findRefund _ => pick seed [.lookup (.found "pr_7"), .lookup .absent, .lookup .unavailable]
  | .notify .. => .notified

/-- The responses of a run against the random world from `seed`. -/
def responses (w : Workflow RefundRequest State Request Response Outcome) (input : RefundRequest) (seed : Nat) : List Response :=
  go (w.start input) seed 20
where
  go : Step State Request Outcome → Nat → Nat → List Response
    | .await st q, seed, n + 1 =>
      let r := answer seed q
      r :: go (w.resume st r) (next seed) n
    | _, _, _ => []

/-- Runs of `reconcile`, for a refund that was unsettled. -/
def reconciled : List (RefundRequest × List Response) := [
  -- it was made after all
  (req 2500, [.payment (some pay), .lookup (.found "pr_9"), .recorded, .notified]),
  -- it was not
  (req 2500, [.payment (some pay), .lookup .absent, .notified]),
  -- not known yet
  (req 2500, [.payment (some pay), .lookup .unavailable]),
  (req 2500, [.payment none]),
  (req 2500, [.payment (some { pay with id := "pay_2" })]),
  -- the host answers with the wrong kind of response
  (req 2500, [.payment (some pay), .provider (.accepted "pr_9")]),
  (req 2500, [.payment (some pay), .lookup (.found "pr_9"), .notified]),
  (req 2500, [.payment (some pay), .lookup (.found "pr_9"), .recorded, .recorded])
]

def random : List (RefundRequest × List Response) :=
  (List.range 40).map fun i =>
    let seed := next (i + 1)
    let input := { req (pick (next seed) [100, 2500, 2500, 4000, 4001]) with refundId := s!"re_r{i}" }
    (input, responses workflow input seed)

def main : IO Unit := do
  let traces := (scenarios ++ random).map (fun (input, rs) => workflow.trace "Refund.workflow" input rs) ++
    reconciled.map fun (input, rs) => reconciliation.trace "Refund.reconciliation" input rs
  IO.println ("[\n" ++ ",\n".intercalate (traces.map encodeJson) ++ "\n]")
