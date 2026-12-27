// The generated Go against Lean's own runs (vectors/consent.json, computed by
// vectors/Vectors.lean). Fed Lean's responses, the generated workflow takes
// Lean's steps.
package consentcheck

import (
	"encoding/json"
	"os"
	"reflect"
	"strings"
	"testing"

	"leanto.gen/examples/consent"
	"leanto.gen/rt"
)

type step = consent.Step[consent.State, consent.Request, consent.Outcome]
type await = consent.StepAwait[consent.State, consent.Request, consent.Outcome]

// The parts of Lean's JSON that the workflow is given: a number is a string
// of digits, a constructor its name as the "tag" beside its fields.
type vector struct {
	Input struct {
		Action                          action
		AgentId, RequestedAt, ExpiresAt string
		Policy                          struct{ LowMax, MediumMax string }
	}
	Steps []struct {
		Step     any
		Response *response
	}
}
type action struct{ Id, Kind, Target, Params, Amount, Unit, Digest string }
type evidence struct {
	Tag, Text, RequestId, Digest, Token string
	Up, Valid                           bool
}
type response struct {
	Tag       string
	Ev        evidence
	Action    action
	Now       string
	Valid, Ok bool
}

func (a action) value() consent.ActionDesc {
	return consent.ActionDesc{Id: a.Id, Kind: a.Kind, Target: a.Target, Params: a.Params,
		Amount: rt.NatFromString(a.Amount), Unit: a.Unit, Digest: a.Digest}
}

func (e evidence) value(t *testing.T) consent.Evidence {
	t.Helper()
	switch e.Tag {
	case "userMessage":
		return consent.EvidenceUserMessage{Text: e.Text}
	case "reaction":
		return consent.EvidenceReaction{RequestId: e.RequestId, Up: e.Up}
	case "signedLink":
		return consent.EvidenceSignedLink{RequestId: e.RequestId, Digest: e.Digest, Token: e.Token}
	case "signedLinkChecked":
		return consent.EvidenceSignedLinkChecked{RequestId: e.RequestId, Digest: e.Digest, Valid: e.Valid}
	case "modelClaim":
		return consent.EvidenceModelClaim{Text: e.Text}
	}
	t.Fatalf("evidence %+v", e)
	return nil
}

func (r response) value(t *testing.T) consent.Response {
	t.Helper()
	switch r.Tag {
	case "evidenceReceived":
		return consent.ResponseEvidenceReceived{Ev: r.Ev.value(t)}
	case "executeRequested":
		return consent.ResponseExecuteRequested{Action: r.Action.value(), Now: rt.NatFromString(r.Now)}
	case "tick":
		return consent.ResponseTick{Now: rt.NatFromString(r.Now)}
	case "linkVerdict":
		return consent.ResponseLinkVerdict{Valid: r.Valid}
	case "actionDone":
		return consent.ResponseActionDone{Ok: r.Ok}
	case "notified":
		return consent.ResponseNotified{}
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
	case reflect.Bool:
		return v.Bool()
	case reflect.Slice:
		xs := make([]any, v.Len())
		for i := range xs {
			xs[i] = toJSON(v.Index(i))
		}
		return xs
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
	b, err := os.ReadFile("../../vectors/consent.json")
	if err != nil {
		t.Fatal(err)
	}
	var vectors []vector
	if err := json.Unmarshal(b, &vectors); err != nil {
		t.Fatal(err)
	}
	if len(vectors) < 8 {
		t.Fatalf("%d vectors, expected 8 or more", len(vectors))
	}
	for i, v := range vectors {
		if len(v.Steps) == 0 {
			t.Fatalf("vector %d has no steps", i)
		}
		in := v.Input
		var s step = consent.Start(consent.ConsentRequest{Action: in.Action.value(), AgentId: in.AgentId,
			RequestedAt: rt.NatFromString(in.RequestedAt), ExpiresAt: rt.NatFromString(in.ExpiresAt),
			Policy: consent.Policy{LowMax: rt.NatFromString(in.Policy.LowMax), MediumMax: rt.NatFromString(in.Policy.MediumMax)}})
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
			s = consent.Resume(a.State, e.Response.value(t))
		}
	}
}
