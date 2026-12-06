// Consuming entry points (`StepConsume`, Leanto/Own.lean "The boundary with
// host code"; samples/Go F1): host code drives a state machine one event at
// a time, `s = hoststep.StepConsume(s, e)`, and the state's slices are
// updated in place. Every final state must be Lean's
// (tests/vectors/HostStep.lean), through the consuming and the plain
// functions alike, and a plain call must leave its argument as it was.
package tests

import (
	"testing"

	"leanto.gen/fixtures/hoststep"
	"leanto.gen/rt"
)

type hostStepLog struct {
	Log   []string
	Count string
}

type hostStepCase struct {
	Events    []string
	Step      hostStepLog
	StepOut   hostStepLog
	Outs      []string
	StepReset hostStepLog
	PushEvent []string
	StepOuter struct {
		Inner hostStepLog
		Name  string
		Seen  []string
	}
	Total string
}

func natStrings(xs []rt.Nat) []string {
	out := make([]string, len(xs))
	for i, x := range xs {
		out[i] = x.String()
	}
	return out
}

func logOf(s hoststep.Log) hostStepLog {
	return hostStepLog{Log: natStrings(s.Log), Count: s.Count.String()}
}

func hostStepCases(t *testing.T) []hostStepCase {
	t.Helper()
	var cases []hostStepCase
	readVectors(t, "hoststep.json", &cases)
	if len(cases) == 0 {
		t.Fatal("no cases in hoststep.json")
	}
	return cases
}

func hostStepEvents(t *testing.T, c hostStepCase) []rt.Nat {
	t.Helper()
	es := make([]rt.Nat, len(c.Events))
	for i, e := range c.Events {
		es[i] = natOf(e)
	}
	return es
}

func TestConsumeGivesLeansStates(t *testing.T) {
	for _, c := range hostStepCases(t) {
		var s, u, r hoststep.Log
		var xs []rt.Nat
		o := hoststep.Outer{Name: "o"}
		var outs []rt.Nat
		for _, e := range hostStepEvents(t, c) {
			s = hoststep.StepConsume(s, e)
			p := hoststep.StepOutConsume(u, e)
			u = p.Fst
			outs = append(outs, p.Snd)
			r = hoststep.StepResetConsume(r, e)
			xs = hoststep.PushEventConsume(xs, e)
			o = hoststep.StepOuterConsume(o, e)
		}
		at := c.Events
		eq(t, logOf(s), c.Step, at)
		eq(t, logOf(u), c.StepOut, at)
		eq(t, natStrings(outs), c.Outs, at)
		eq(t, logOf(r), c.StepReset, at)
		eq(t, natStrings(xs), c.PushEvent, at)
		eq(t, logOf(o.Inner), c.StepOuter.Inner, at)
		eq(t, o.Name, c.StepOuter.Name, at)
		eq(t, natStrings(o.Seen), c.StepOuter.Seen, at)
		eq(t, hoststep.Total(s).String(), c.Total, at)
	}
}

func TestPlainStepLeavesItsArgument(t *testing.T) {
	for _, c := range hostStepCases(t) {
		var s, r hoststep.Log
		type kept struct {
			v hoststep.Log
			j hostStepLog
		}
		var ks []kept
		for _, e := range hostStepEvents(t, c) {
			ks = append(ks, kept{s, logOf(s)}, kept{r, logOf(r)})
			s = hoststep.Step(s, e)
			r = hoststep.StepReset(r, e)
		}
		eq(t, logOf(s), c.Step, c.Events)
		eq(t, logOf(r), c.StepReset, c.Events)
		for _, k := range ks {
			eq(t, logOf(k.v), k.j, c.Events)
		}
	}
}

// A slice with room past its length, passed to a consuming function, is
// appended to in place; passed to a plain one, its backing array is never
// written (a plain function owns nothing it is passed).
func TestConsumeRoomPastTheLength(t *testing.T) {
	backing := make([]rt.Nat, 4)
	copy(backing, nats(1, 7, 7, 7))
	s := hoststep.Log{Log: backing[:1], Count: n(1)}
	plain := hoststep.Step(s, n(5))
	eq(t, backing, nats(1, 7, 7, 7))
	eq(t, logOf(plain), logOf(hoststep.StepConsume(hoststep.Log{Log: nats(1), Count: n(1)}, n(5))))
}

// `stepReset` puts the constant `seed` in the log on 0; the next consuming
// calls update that log in place, which must not change `seed`.
func TestConsumeCopiesAConstant(t *testing.T) {
	var lean hostStepLog
	for _, c := range hostStepCases(t) {
		if len(c.Events) == 1 && c.Events[0] == "0" {
			lean = c.StepReset
		}
	}
	r := hoststep.StepResetConsume(hoststep.Log{}, n(0))
	for _, e := range nats(1, 2, 3) {
		r = hoststep.StepResetConsume(r, e)
	}
	eq(t, logOf(hoststep.StepReset(hoststep.Log{}, n(0))), lean)
	eq(t, logOf(hoststep.StepResetConsume(hoststep.Log{}, n(0))), lean)
}
