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
   action. Now it changes nothing: the state is unchanged and the
   side-effect-free `awaitExecution` wait is re-issued (never
   `executeAction` again, which could charge twice; never a refusal,
   which a benign tick does not deserve — the host may still complete
   the action). Only `actionDone` leaves `.executing`, and then
   completes the workflow.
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

def isAwaitExecution : Request → Bool
  | .awaitExecution _ => true
  | _ => false

#guard (resume execState (.tick 3000)) ==
  .await execState (.awaitExecution (req 1000).action.id)
#guard (resume execState (.evidenceReceived (.modelClaim "wait"))) ==
  .await execState (.awaitExecution (req 1000).action.id)

-- (1b) Trace: another response arrives while executing, then
-- `actionDone`; the run ends executedDone, with exactly one
-- executeAction, one awaitExecution re-wait, and never a return to
-- askUser after the executeAction step.
def lostActionTrace := workflow.steps (req 1000)
  [.evidenceReceived (.userMessage "yes"),
   .executeRequested (purch 1000) 2000,
   .evidenceReceived (.modelClaim "wait"),
   .actionDone true, .notified]

#guard lostActionTrace.getLast? == some (.done (.executedDone (purch 1000)))
#guard (workflow.requests (req 1000)
    [.evidenceReceived (.userMessage "yes"),
     .executeRequested (purch 1000) 2000,
     .evidenceReceived (.modelClaim "wait"),
     .actionDone true, .notified]).countP Request.isExecute == 1
#guard (workflow.requests (req 1000)
    [.evidenceReceived (.userMessage "yes"),
     .executeRequested (purch 1000) 2000,
     .evidenceReceived (.modelClaim "wait"),
     .actionDone true, .notified]).countP isAwaitExecution == 1

-- (1c) Trace: a second execute attempt while executing (the old
-- double-execute vector) is likewise ignored as a re-wait, not a
-- second charge; the eventual actionDone completes the workflow.
#guard (workflow.steps (req 1000)
    [.evidenceReceived (.userMessage "yes"),
     .executeRequested (purch 1000) 2000,
     .executeRequested (purch 1000) 2000,
     .actionDone true, .notified]).getLast? ==
  some (.done (.executedDone (purch 1000)))

-- (1d') A genuinely failed action still refuses: actionDone false.
#guard (resume execState (.actionDone false)) ==
  finish execState (.refusedDone "the host reported the action failed")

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

-- (1e) Amount changed 1000 -> 999 with the digest field kept: the
-- presented action differs from the consented one (full equality), so
-- it is refused even though its digest string is the consented
-- action's digest; the consented action then runs. (The same trace is
-- a vector in apps/consent/vectors/Vectors.lean.)
def changedAmount : ActionDesc := { purch 1000 with amount := 999 }

#guard changedAmount.digest == (purch 1000).digest
#guard changedAmount != purch 1000
#guard (workflow.steps (req 1000)
    [.evidenceReceived (.userMessage "yes"),
     .executeRequested changedAmount 2000,
     .executeRequested (purch 1000) 3000,
     .actionDone true, .notified]).getLast? ==
  some (.done (.executedDone (purch 1000)))
#guard (workflow.requests (req 1000)
    [.evidenceReceived (.userMessage "yes"),
     .executeRequested changedAmount 2000,
     .executeRequested (purch 1000) 3000,
     .actionDone true, .notified]).countP Request.isExecute == 1

-- (2c) The legitimate round trip still works: a signed link token, a
-- (spurious tick ignored while verifying), the host's verdict, execute.
#guard (workflow.steps (req 10000)
    [.evidenceReceived (.signedLink "req_1" (purch 10000).digest "tok_123"),
     .tick 1500, .linkVerdict true,
     .executeRequested (purch 10000) 2000,
     .actionDone true, .notified]).getLast? ==
  some (.done (.executedDone (purch 10000)))

end ConsentAuditTest
