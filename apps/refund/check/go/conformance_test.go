// The generated Go against Lean's own runs (vectors/refund.json, computed by
// vectors/Vectors.lean). Fed Lean's responses, the generated workflow takes
// Lean's steps, and the generated trace recorder (WorkflowRecorder) writes
// Lean's trace text, byte for byte (docs/workflows.md, "Recording traces in
// the host").
package refundcheck

import (
	"encoding/json"
	"os"
	"strings"
	"testing"

	"leanto.gen/lean"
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

// recordTrace runs the generated workflow through its trace recorder on a
// vector's input and responses, and returns the trace it wrote.
func recordTrace(t *testing.T, line string) string {
	t.Helper()
	var raw rawTrace
	if err := json.Unmarshal([]byte(line), &raw); err != nil {
		t.Fatal(err)
	}
	input, err := workflow.RefundRequestCodec().Decode(string(raw.Input))
	if err != nil {
		t.Fatalf("input: %v", err)
	}
	respC := workflow.ResponseCodec()

	run := workflow.WorkflowRecorder()
	step := run.Start(input)
	for k, e := range raw.Steps {
		if string(e.Response) == "null" {
			break
		}
		aw, ok := step.(lean.LeantoStepAwait[workflow.State, workflow.Request, workflow.Outcome])
		if !ok {
			t.Fatalf("step %d is done, but Lean recorded a response after it", k)
		}
		r, err := respC.Decode(string(e.Response))
		if err != nil {
			t.Fatalf("response %d: %v", k, err)
		}
		step = run.Resume(aw.State, r)
	}
	return run.Text()
}

func TestTracesAreLeans(t *testing.T) {
	for i, line := range vectorTraces(t) {
		if got := recordTrace(t, line); got != line {
			t.Fatalf("vector %d differs from Lean's trace text:\n lean: %s\n go:   %s", i, line, got)
		}
	}
}

func TestResumeBeforeStartPanics(t *testing.T) {
	defer func() {
		if recover() == nil {
			t.Fatal("Resume before Start did not panic")
		}
	}()
	workflow.WorkflowRecorder().Resume(workflow.State{}, workflow.ResponseNotified{})
}
