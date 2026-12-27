// The generated Go against Lean's own runs (vectors/refund.json, computed by
// vectors/Vectors.lean). Fed Lean's responses, the generated workflow takes
// Lean's steps.
package refundcheck

import (
	"encoding/json"
	"os"
	"reflect"
	"strings"
	"testing"

	"leanto.gen/refund/workflow"
	"leanto.gen/rt"
)

type step = workflow.Step[workflow.State, workflow.Request, workflow.Outcome]
type await = workflow.StepAwait[workflow.State, workflow.Request, workflow.Outcome]

// The parts of Lean's JSON that the workflow is given: a number is a string
// of digits, a constructor its name as the "tag" beside its fields.
type vector struct {
	Workflow string
	Input    struct{ RefundId, PaymentId, AmountCents, Reason string }
	Steps    []struct {
		Step     any
		Response *response
	}
}
type response struct {
	Tag     string
	Payment *struct{ Id, Customer, AmountCents, RefundedCents string }
	Result  struct{ Tag, Ref, Reason string }
}

func (r response) value(t *testing.T) workflow.Response {
	t.Helper()
	switch r.Tag {
	case "payment":
		if r.Payment == nil {
			return workflow.ResponsePayment{}
		}
		p := r.Payment
		return workflow.ResponsePayment{Payment: &workflow.Payment{Id: p.Id, Customer: p.Customer,
			AmountCents: rt.NatFromString(p.AmountCents), RefundedCents: rt.NatFromString(p.RefundedCents)}}
	case "provider":
		switch r.Result.Tag {
		case "accepted":
			return workflow.ResponseProvider{Result: workflow.ProviderResultAccepted{Ref: r.Result.Ref}}
		case "declined":
			return workflow.ResponseProvider{Result: workflow.ProviderResultDeclined{Reason: r.Result.Reason}}
		case "unavailable":
			return workflow.ResponseProvider{Result: workflow.ProviderResultUnavailable{}}
		}
	case "timerFired":
		return workflow.ResponseTimerFired{}
	case "recorded":
		return workflow.ResponseRecorded{}
	case "lookup":
		switch r.Result.Tag {
		case "found":
			return workflow.ResponseLookup{Result: workflow.LookupFound{Ref: r.Result.Ref}}
		case "absent":
			return workflow.ResponseLookup{Result: workflow.LookupAbsent{}}
		case "unavailable":
			return workflow.ResponseLookup{Result: workflow.LookupUnavailable{}}
		}
	case "notified":
		return workflow.ResponseNotified{}
	}
	t.Fatalf("response %+v", r)
	return nil
}

func lower(s string) string { return strings.ToLower(s[:1]) + s[1:] }

// toJSON is what Lean's JSON has for v.
func toJSON(v reflect.Value) any {
	if n, ok := v.Interface().(rt.Nat); ok {
		return n.String()
	}
	switch v.Kind() {
	case reflect.String:
		return v.String()
	case reflect.Interface: // a union: its constructor's type is named after it
		union, _, _ := strings.Cut(v.Type().Name(), "[")
		ctor, _, _ := strings.Cut(v.Elem().Type().Name(), "[")
		o := toJSON(v.Elem()).(map[string]any)
		o["tag"] = lower(strings.TrimPrefix(ctor, union))
		return o
	case reflect.Struct:
		o := map[string]any{}
		for i := range v.NumField() {
			o[lower(v.Type().Field(i).Name)] = toJSON(v.Field(i))
		}
		return o
	}
	panic(v.Type().String())
}

func TestStepsAreLeans(t *testing.T) {
	b, err := os.ReadFile("../../vectors/refund.json")
	if err != nil {
		t.Fatal(err)
	}
	var vectors []vector
	if err := json.Unmarshal(b, &vectors); err != nil {
		t.Fatal(err)
	}
	if len(vectors) <= 40 {
		t.Fatalf("%d vectors, expected more than 40", len(vectors))
	}
	began := map[string]int{}
	for i, v := range vectors {
		begin := map[string]func(workflow.RefundRequest) step{
			"Refund.workflow": workflow.Start, "Refund.reconciliation": workflow.Reconcile}[v.Workflow]
		if begin == nil {
			t.Fatalf("vector %d: workflow %q", i, v.Workflow)
		}
		began[v.Workflow]++
		s := begin(workflow.RefundRequest{RefundId: v.Input.RefundId, PaymentId: v.Input.PaymentId,
			AmountCents: rt.NatFromString(v.Input.AmountCents), Reason: v.Input.Reason})
		for k, e := range v.Steps {
			if got := toJSON(reflect.ValueOf(&s).Elem()); !reflect.DeepEqual(got, e.Step) {
				t.Fatalf("vector %d, step %d:\n lean: %v\n go:   %v", i, k, e.Step, got)
			}
			if e.Response == nil {
				if k != len(v.Steps)-1 {
					t.Fatalf("vector %d: no response to step %d", i, k)
				}
				break
			}
			a, ok := s.(await)
			if !ok {
				t.Fatalf("vector %d: step %d is done, but Lean has a response to it", i, k)
			}
			s = workflow.Resume(a.State, e.Response.value(t))
		}
	}
	if len(began) != 2 {
		t.Fatalf("runs of %v, expected both workflows", began)
	}
}
