import Leanto

/-! # Workflow: customer onboarding (hard corpus, program 19)

A new customer is onboarded in three steps: an identity check (KYC) with an
outside provider, the opening of a bank account, and a welcome email. The
provider is sometimes unavailable, so the identity check is retried with a
backoff; the account opening is not retried, because a failure there needs a
person.

The workflow performs none of these effects. `start` and `resume` return the
next `Request` for the host to perform, with the `State` to resume from, or the
`Outcome`. The host performs the request and calls `resume` with the
`Response`. Leanto runs the decisions below in Lean; the host runs the effects.

Business rules:

* **Three KYC attempts at most.** An unavailable provider is retried after a
  backoff of 1000 ms, then 2000 ms, then the workflow gives up with `failed`.
  A provider that refuses (`rejected`) is final: no retry.
* **Backoff is linear, not exponential,** so the longest wait is bounded and
  the host's timer table stays small.
* **Account opening is not retried.** A refused account ends the workflow as
  `rejected` with the reason `bank`, for a person to review.
* **A response of the wrong kind** (a timer firing while the bank is being
  asked) ends the workflow as `failed`. The workflow never guesses which
  request a stray response answers.
* **Every request carries the applicant's id**, so a host's retry of a request
  is recognised by the provider and by the database as the same request.
-/

namespace Onboarding

open Leanto

/-- The applicant, as the sales system sends them. -/
@[leanto] structure Applicant where
  id : String
  country : String
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The result of the identity check, as the provider reports it. -/
@[leanto] inductive KycResult where
  /-- The applicant is who they say. -/
  | passed
  /-- The provider refused the applicant. -/
  | rejected
  /-- The provider did not answer (a timeout or a 5xx). -/
  | unavailable
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The effects the workflow asks the host for. -/
@[leanto] inductive Request where
  /-- HTTP: the identity check for the applicant. -/
  | kycCheck (id : String)
  /-- Timer: resume after `ms` milliseconds. -/
  | sleep (ms : Nat)
  /-- Database write: open the bank account. -/
  | openAccount (id : String)
  /-- Email: the welcome message. -/
  | welcome (id : String) (text : String)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- What the host reports back. -/
@[leanto] inductive Response where
  /-- The provider's answer to `kycCheck`. -/
  | kyc (result : KycResult)
  /-- The timer fired. -/
  | timerFired
  /-- The bank's answer to `openAccount`. -/
  | account (ok : Bool)
  /-- The email was sent. -/
  | welcomed
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- Where the workflow is between two requests. -/
@[leanto] inductive Phase where
  | checking
  | backingOff
  | banking
  | welcoming
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The state the host stores between requests. -/
@[leanto] structure State where
  id : String
  phase : Phase
  /-- KYC attempts made so far (the attempt in progress included). -/
  attempts : Nat
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- How the workflow ended. -/
@[leanto] inductive Outcome where
  /-- The account is open and the welcome was sent. -/
  | approved (id : String)
  /-- A person must review: the reason names the step that refused. -/
  | rejected (id : String) (reason : String)
  /-- The workflow could not finish: the attempts made, or a stray response. -/
  | failed (id : String) (attempts : Nat)
  deriving Repr, BEq, Inhabited, EncodeJson, DecodeJson

/-- The maximum number of KYC attempts. -/
@[leanto] def maxAttempts : Nat := 3

/-- The backoff before attempt `n + 1`, in milliseconds (linear). -/
@[leanto] def backoffMs (attempt : Nat) : Nat := 1000 * attempt

/-- The first request: the identity check. -/
@[leanto] def start (a : Applicant) : Step State Request Outcome :=
  .await { id := a.id, phase := .checking, attempts := 1 } (.kycCheck a.id)

/-- The next step after a KYC answer for an applicant in the checking phase. -/
def afterKyc (s : State) (r : KycResult) : Step State Request Outcome :=
  match r with
  | .passed => .await { s with phase := .banking } (.openAccount s.id)
  | .rejected => .done (.rejected s.id "kyc")
  | .unavailable =>
    if s.attempts ≥ maxAttempts then .done (.failed s.id s.attempts)
    else .await { s with phase := .backingOff } (.sleep (backoffMs s.attempts))

/-- The workflow's next step, given the stored state and the host's response. -/
@[leanto] def resume (s : State) (r : Response) : Step State Request Outcome :=
  match s.phase, r with
  | .checking, .kyc k => afterKyc s k
  | .backingOff, .timerFired =>
    .await { s with phase := .checking, attempts := s.attempts + 1 } (.kycCheck s.id)
  | .banking, .account true =>
    .await { s with phase := .welcoming } (.welcome s.id "welcome")
  | .banking, .account false => .done (.rejected s.id "bank")
  | .welcoming, .welcomed => .done (.approved s.id)
  | _, _ => .done (.failed s.id s.attempts)

/-- The workflow, as the host runs it. -/
@[leanto] def workflow : Workflow Applicant State Request Response Outcome := { start, resume }

/-- A response from a code: 0 passed, 1 rejected, 2 unavailable, 3 timer fired,
4 account opened, 5 account refused, 6 welcomed; any other code is a stray
response. -/
@[leanto] def responseOf (code : Nat) : Response :=
  match code with
  | 0 => .kyc .passed
  | 1 => .kyc .rejected
  | 2 => .kyc .unavailable
  | 3 => .timerFired
  | 4 => .account true
  | 5 => .account false
  | _ => .welcomed

/-- The requests the workflow makes for an applicant, given response codes. -/
@[leanto] def requestsFor (id : String) (codes : List Nat) : List Request :=
  Workflow.requests workflow { id, country := "" } (codes.map responseOf)

/-- The final outcome for an applicant, given response codes. -/
@[leanto] def outcomeFor (id : String) (codes : List Nat) : Outcome :=
  match (Workflow.steps workflow { id, country := "" } (codes.map responseOf)).getLast? with
  | some (.done o) => o
  | _ => .failed id 0

/-- The number of requests the host performs, given response codes. -/
@[leanto] def requestCount (id : String) (codes : List Nat) : Nat :=
  (requestsFor id codes).length

/-- Whether the workflow reaches the bank step, given response codes. -/
@[leanto] def reachesBank (id : String) (codes : List Nat) : Bool :=
  (requestsFor id codes).any fun r =>
    match r with
    | .openAccount _ => true
    | _ => false

/-- The number of KYC attempts made, given response codes. -/
@[leanto] def kycAttempts (id : String) (codes : List Nat) : Nat :=
  (requestsFor id codes).foldl (fun n r =>
    match r with
    | .kycCheck _ => n + 1
    | _ => n) 0

/-- The total backoff the host waits, in milliseconds, given response codes. -/
@[leanto] def totalBackoffMs (id : String) (codes : List Nat) : Nat :=
  (requestsFor id codes).foldl (fun total r =>
    match r with
    | .sleep ms => total + ms
    | _ => total) 0

/-- The outcome as a short tag, for the sales dashboard. -/
@[leanto] def outcomeTag (id : String) (codes : List Nat) : String :=
  match outcomeFor id codes with
  | .approved _ => "approved"
  | .rejected _ reason => s!"rejected:{reason}"
  | .failed _ n => s!"failed:{n}"

end Onboarding
