import Leanto

/-!
# `Leanto.Workflow`: runs and traces (bin/test runs this file)

A tiny workflow: count to a limit, one request per step.
-/

open Leanto

namespace WorkflowTest

inductive Req | ping (n : Nat) deriving Repr, BEq
inductive Resp | pong | stop deriving Repr, BEq

def wf : Workflow Nat Nat Req Resp String where
  start limit := if limit == 0 then .done "nothing to do" else .await 1 (.ping 1)
  resume n r := match r with
    | .stop => .done s!"stopped at {n}"
    | .pong => if n ≥ 3 then .done "three" else .await (n + 1) (.ping (n + 1))

#guard wf.requests 5 [.pong, .pong, .pong] == [.ping 1, .ping 2, .ping 3]
#guard (wf.steps 5 [.pong, .stop]).getLast? == some (.done "stopped at 2")
#guard (wf.runWith (fun _ => .pong) 5 10).2.length == 3

-- a trace: every step with the response that it got; the last one has none
#guard ((wf.trace "WorkflowTest.wf" 5 [.pong, .pong, .pong]).steps.map (·.response)) == [some .pong, some .pong, some .pong, none]
#guard (wf.trace "WorkflowTest.wf" 0 []).steps == [{ step := .done "nothing to do", response := none }]
#guard ((wf.trace "WorkflowTest.wf" 5 [.pong]).steps.map (·.step)) == wf.steps 5 [.pong]

end WorkflowTest
