// The generated Go against Lean's own runs (vectors/refund.json, computed by
// vectors/Vectors.lean). Fed Lean's responses, the generated workflow takes
// Lean's steps, and the generated WorkflowTrace of the run is Lean's trace
// text, byte for byte.
package refundcheck

import (
	"encoding/json"
	"os"
	"strings"
	"testing"

	"leanto.gen/refund/workflow"
)

// vectorTraces returns the traces of vectors/refund.json: Lean writes one
// per line, between the array's brackets.
func vectorTraces(t *testing.T) []string {
	t.Helper()
	b, err := os.ReadFile("../../vectors/refund.json")
	if err != nil {
		t.Fatal(err)
	}
	var out []string
	for _, line := range strings.Split(string(b), "\n") {
		line = strings.TrimSuffix(line, ",")
		if !strings.HasPrefix(line, "{") {
			continue
		}
		if !strings.HasSuffix(line, "}") {
			t.Fatalf("a vector that is not one trace on one line: %.80s", line)
		}
		out = append(out, line)
	}
	if len(out) <= 40 {
		t.Fatalf("%d vectors, expected more than 40", len(out))
	}
	return out
}

// rawTrace keeps each field's bytes as Lean wrote them; the expected values
// are only read from it.
type rawTrace struct {
	Input json.RawMessage `json:"input"`
	Steps []struct {
		Response json.RawMessage `json:"response"`
	} `json:"steps"`
}

// recordTrace runs the generated workflow (WorkflowStart, WorkflowNext) on a
// vector's input and responses, and returns the trace it wrote.
func recordTrace(t *testing.T, line string) string {
	t.Helper()
	var raw rawTrace
	if err := json.Unmarshal([]byte(line), &raw); err != nil {
		t.Fatal(err)
	}
	in, ok := workflow.DecodeRefundRequest(string(raw.Input)).(workflow.ExceptOk[string, workflow.RefundRequest])
	if !ok {
		t.Fatalf("input: %s", raw.Input)
	}
	run := workflow.WorkflowStart(in.A)
	for k, e := range raw.Steps {
		if string(e.Response) == "null" {
			break
		}
		if _, ok := run.Step.(workflow.StepAwait[workflow.State, workflow.Request, workflow.Outcome]); !ok {
			t.Fatalf("step %d is done, but Lean recorded a response after it", k)
		}
		r, ok := workflow.DecodeResponse(string(e.Response)).(workflow.ExceptOk[string, workflow.Response])
		if !ok {
			t.Fatalf("response %d: %s", k, e.Response)
		}
		run = workflow.WorkflowNext(run, r.A)
	}
	return workflow.WorkflowTrace(run)
}

func TestTracesAreLeans(t *testing.T) {
	for i, line := range vectorTraces(t) {
		if got := recordTrace(t, line); got != line {
			t.Fatalf("vector %d differs from Lean's trace text:\n lean: %s\n go:   %s", i, line, got)
		}
	}
}

// Was "Resume before Start panics": a run only comes from WorkflowStart now.
// What is left to check is a run that is done: a response changes nothing.
func TestResponseToADoneRun(t *testing.T) {
	run := workflow.WorkflowStart(workflow.RefundRequest{})
	if _, done := run.Step.(workflow.StepDone[workflow.State, workflow.Request, workflow.Outcome]); !done {
		t.Fatal("an amount of 0 is rejected at once")
	}
	if got := workflow.WorkflowTrace(workflow.WorkflowNext(run, workflow.ResponseNotified{})); got != workflow.WorkflowTrace(run) {
		t.Fatalf("a response to a done run changed its trace:\n %s\n %s", workflow.WorkflowTrace(run), got)
	}
}
