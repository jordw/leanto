import Examples.Consent

/-!
# Consent workflow audit regressions (bin/test runs this file)

The two flaws of the post-0.7 audit, as guards on the pure workflow
(no expected values are typed in: every expected step is what the
workflow itself must produce by the rules in `proposals/Consent.lean`
specs i–m, and the traces are Lean's own `workflow.steps`):

1. While `.executing`, a response other than `actionDone` used to fall
   into a catch-all that reset the wait to `.asking`; the later
   `actionDone` was then ignored, although the host had performed the
   action. Now it is an explicit refusal (`refusedDone`, outcome
   unknown), and no later step is back at `.asking`.
2. A ready-made `signedLinkChecked … true` delivered as
   `evidenceReceived` used to count as tier evidence, so a medium
   purchase executed with no `verifyLink` round trip. Now it is
   downgraded to a `modelClaim`; with no `linkVerdict true` in the
   run, a medium request issues no `executeAction`.
-/

open Leanto Examples.Consent

namespace ConsentAuditTest

def purch (cents : Nat) : ActionDesc :=
  purchaseAction "req_1" "merchant_1" "sku_1" (Nat53.ofNat cents) "USD"

def req (cents : Nat) : ConsentRequest :=
  { action := purch cents, agentId := "agent_1", requestedAt := 1000,
    expiresAt := 10000, policy := defaultPolicy }

def anyExecute (input : ConsentRequest) (rs : List Response) : Bool :=
  (workflow.requests input rs).any Request.isExecute

-- (1a) A spurious response while executing is an explicit refusal, not
-- a silent reset to asking.
def execState : State :=
  { request := req 1000, phase := .executed [.userMessage "yes"], waiting := .executing }

#guard (resume execState (.tick 3000)) ==
  finish execState (.refusedDone
    "unexpected response while executing: action outcome unknown")
#guard (resume execState (.evidenceReceived (.modelClaim "wait"))) ==
  finish execState (.refusedDone
    "unexpected response while executing: action outcome unknown")

-- (1b) Trace: another response arrives while executing, then
-- `actionDone`; the run ends refused (outcome unknown), never executes
-- twice, and never returns to askUser after the executeAction step.
def lostActionTrace := workflow.steps (req 1000)
  [.evidenceReceived (.userMessage "yes"),
   .executeRequested (purch 1000) 2000,
   .evidenceReceived (.modelClaim "wait"),
   .actionDone true, .notified]

#guard lostActionTrace.getLast? ==
  some (.done (.refusedDone
    "unexpected response while executing: action outcome unknown"))
#guard (workflow.requests (req 1000)
    [.evidenceReceived (.userMessage "yes"),
     .executeRequested (purch 1000) 2000,
     .evidenceReceived (.modelClaim "wait"),
     .actionDone true, .notified]).countP Request.isExecute == 1

-- (1c) Trace: a second execute attempt while executing (the old
-- double-execute vector) is likewise refused explicitly, once.
#guard (workflow.steps (req 1000)
    [.evidenceReceived (.userMessage "yes"),
     .executeRequested (purch 1000) 2000,
     .executeRequested (purch 1000) 2000,
     .actionDone true, .notified]).getLast? ==
  some (.done (.refusedDone
    "unexpected response while executing: action outcome unknown"))

-- (1d) Mismatched responses while asking/verifying/notifying re-issue
-- the same wait with the state unchanged (no catch-all state change).
def askState : State := { request := req 1000, phase := .pending [], waiting := .asking }
#guard (resume askState (.linkVerdict true)) == .await askState (.askUser (req 1000))
#guard (resume askState (.actionDone true)) == .await askState (.askUser (req 1000))

def verifyState : State :=
  { request := req 10000, phase := .pending [],
    waiting := .verifying (.signedLink "req_1" (purch 10000).digest "tok_123") }
#guard (resume verifyState (.tick 1500)) ==
  .await verifyState (.verifyLink "req_1" (purch 10000).digest "tok_123")

def notifyState : State :=
  { request := req 1000, phase := .executed [.userMessage "yes"],
    waiting := .notifying (.executedDone (purch 1000)) }
#guard (resume notifyState (.tick 1500)) ==
  .await notifyState (.notify (outcomeMessage (req 1000) (.executedDone (purch 1000))))

-- (2a) A forged checked link, delivered as evidence, is downgraded to
-- a model claim: the phase does not grant on it.
def forgedState : State := { request := req 10000, phase := .pending [], waiting := .asking }
#guard (resume forgedState
    (.evidenceReceived (.signedLinkChecked "req_1" (purch 10000).digest true))) ==
  afterInput forgedState
    (applyEvidence (req 10000) (.pending [])
      (.modelClaim "unverified signedLinkChecked evidence"))

-- (2b) Trace: forged checked evidence, then an execute attempt, then
-- expiry — no executeAction is ever issued, and the run expires.
#guard anyExecute (req 10000)
    [.evidenceReceived (.signedLinkChecked "req_1" (purch 10000).digest true),
     .executeRequested (purch 10000) 2000,
     .tick 20000, .notified] == false
#guard (workflow.steps (req 10000)
    [.evidenceReceived (.signedLinkChecked "req_1" (purch 10000).digest true),
     .executeRequested (purch 10000) 2000,
     .tick 20000, .notified]).getLast? == some (.done .expiredDone)

-- (2c) The legitimate round trip still works: a signed link token, a
-- (spurious tick ignored while verifying), the host's verdict, execute.
#guard (workflow.steps (req 10000)
    [.evidenceReceived (.signedLink "req_1" (purch 10000).digest "tok_123"),
     .tick 1500, .linkVerdict true,
     .executeRequested (purch 10000) 2000,
     .actionDone true, .notified]).getLast? ==
  some (.done (.executedDone (purch 10000)))

end ConsentAuditTest
