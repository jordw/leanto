import Leanto

/-!
# `Leanto.Workflow`: runs, traces and `replay` (bin/test runs this file)

A tiny workflow (count to a limit, one request per step) and what `replay`
says about traces that agree, stop early, go on after the model is done,
differ, or cannot be read.
-/

open Leanto

namespace ReplayTest

inductive Req | ping (n : Nat) deriving Repr, BEq, EncodeJson, DecodeJson
inductive Resp | pong | stop deriving Repr, BEq, EncodeJson, DecodeJson

def wf : Workflow Nat Nat Req Resp String where
  start limit := if limit == 0 then .done "nothing to do" else .await 1 (.ping 1)
  resume n r := match r with
    | .stop => .done s!"stopped at {n}"
    | .pong => if n ≥ 3 then .done "three" else .await (n + 1) (.ping (n + 1))

def text (t : Workflow.Trace Nat Nat Req Resp String) : String := encodeJson t
def replay (s : String) : Workflow.Report := wf.replayText "ReplayTest.wf" s

#guard wf.requests 5 [.pong, .pong, .pong] == [.ping 1, .ping 2, .ping 3]
#guard (wf.steps 5 [.pong, .stop]).getLast? == some (.done "stopped at 2")
#guard (wf.runWith (fun _ => .pong) 5 10).2.length == 3

-- Lean's own traces agree
#guard (replay (text (wf.trace "ReplayTest.wf" 5 [.pong, .pong, .pong]))).verdict == .agrees 4 true
#guard (replay (text (wf.trace "ReplayTest.wf" 0 []))).verdict == .agrees 1 true
-- a trace that stops while a request is in flight agrees too
#guard (replay (text (wf.trace "ReplayTest.wf" 5 [.pong]))).verdict == .agrees 2 false

-- a host that went one step further than the model
def longer : String :=
  "{\"workflow\":\"ReplayTest.wf\",\"input\":\"0\",\"steps\":[{\"step\":{\"tag\":\"done\",\"result\":\"nothing to do\"},\"response\":\"pong\"},{\"step\":{\"tag\":\"done\",\"result\":\"x\"},\"response\":null}]}"
#guard (replay longer).verdict matches .diverges 1 _

-- a host whose second request differs
def differs : String :=
  "{\"workflow\":\"ReplayTest.wf\",\"input\":\"5\",\"steps\":[{\"step\":{\"tag\":\"await\",\"state\":\"1\",\"request\":{\"tag\":\"ping\",\"n\":\"1\"}},\"response\":\"pong\"},{\"step\":{\"tag\":\"await\",\"state\":\"2\",\"request\":{\"tag\":\"ping\",\"n\":\"7\"}},\"response\":null}]}"
#guard (replay differs).verdict == .diverges 1
  ["  response: \"pong\"",
   "  model:    {\"tag\":\"await\",\"state\":\"2\",\"request\":{\"tag\":\"ping\",\"n\":\"2\"}}",
   "  host:     {\"tag\":\"await\",\"state\":\"2\",\"request\":{\"tag\":\"ping\",\"n\":\"7\"}}",
   "  differences:",
   "    $.request.n: model \"2\", host \"7\""]

-- a host whose resume threw after the response was written: a response with
-- no step after it is never agreement
def unanswered : String :=
  "{\"workflow\":\"ReplayTest.wf\",\"input\":\"5\",\"steps\":[{\"step\":{\"tag\":\"await\",\"state\":\"1\",\"request\":{\"tag\":\"ping\",\"n\":\"1\"}},\"response\":\"pong\"}]}"
#guard (replay unanswered).verdict matches .diverges 1 _

-- traces that cannot be replayed
#guard (replay "{").verdict matches .invalid _
#guard (replay "{\"workflow\":\"Other.wf\",\"input\":\"1\",\"steps\":[]}").verdict ==
  .invalid "$.workflow: the trace is of Other.wf, not ReplayTest.wf"
#guard (replay "{\"workflow\":\"ReplayTest.wf\",\"input\":1,\"steps\":[]}").verdict ==
  .invalid "$.input: expected a Nat as a string of decimal digits, got the number 1"
#guard (replay "{\"workflow\":\"ReplayTest.wf\",\"input\":\"1\",\"steps\":[]}").verdict == .invalid "$.steps: empty"

-- the JSON diff: fields by name, arrays by index
#guard Workflow.jsonDiff "$" (Lean.Json.parse "{\"a\":[1,2],\"b\":{\"c\":true}}").toOption.get!
    (Lean.Json.parse "{\"a\":[1],\"b\":{\"c\":false},\"d\":0}").toOption.get! ==
  ["$.a: model has 2 elements, host 1", "$.b.c: model true, host false", "$.d: host 0, model has no such field"]

end ReplayTest
