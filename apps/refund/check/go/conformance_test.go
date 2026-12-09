// The generated Go against Lean's own runs (vectors/refund.json, computed by
// vectors/Vectors.lean). Fed Lean's responses, the generated workflow takes
// Lean's steps, and the trace it writes is Lean's trace text, byte for byte:
// Go has no generated trace recorder, so the trace is assembled here in the
// format Lean writes (docs/workflows.md, "Recording traces in the host").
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

// recordTrace runs the generated workflow on a vector's input and responses,
// and writes the trace the way Lean does.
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
	stepC := lean.LeantoStepCodec(workflow.StateCodec(), workflow.RequestCodec(), workflow.OutcomeCodec())
	respC := workflow.ResponseCodec()

	var b strings.Builder
	b.WriteString(`{"workflow":"Refund.workflow","input":`)
	b.WriteString(workflow.RefundRequestCodec().Encode(input))
	b.WriteString(`,"steps":[`)
	step := workflow.Start(input)
	for k, e := range raw.Steps {
		if k > 0 {
			b.WriteString(",")
		}
		b.WriteString(`{"step":`)
		b.WriteString(stepC.Encode(step))
		b.WriteString(`,"response":`)
		if string(e.Response) == "null" {
			b.WriteString("null}")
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
		b.WriteString(respC.Encode(r))
		b.WriteString("}")
		step = workflow.Resume(aw.State, r)
	}
	b.WriteString("]}")
	return b.String()
}

func TestTracesAreLeans(t *testing.T) {
	for i, line := range vectorTraces(t) {
		if got := recordTrace(t, line); got != line {
			t.Fatalf("vector %d differs from Lean's trace text:\n lean: %s\n go:   %s", i, line, got)
		}
	}
}
