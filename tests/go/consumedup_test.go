// Consuming entry points whose result holds one slice in two places, or an
// argument's slice beside an updated one (Fixtures/HostStepDup.lean): every
// slice the host is handed must be its own, since the next consuming call
// appends to or sets the one it is passed in place. The host keeps every
// slice a call hands it while it goes on consuming; each must still be
// Lean's (tests/vectors/HostStepDup.lean).
package tests

import (
	"testing"

	"leanto.gen/fixtures/hoststep"
	"leanto.gen/fixtures/hoststepdup"
	"leanto.gen/rt"
)

type hostStepDupTwo struct {
	A []string
	B []string
}

type hostStepDupCase struct {
	Events   []string
	StepDup  hostStepLog
	Dups     [][]string
	StepKeep hostStepLog
	Keeps    [][]string
	Pair     hostStepLog
	Pairs    []hostStepLog
	Twin     hostStepDupTwo
	Shift    hostStepDupTwo
	Carry    hostStepLog
	Carried  hostStepLog
	Held     hostStepLog
}

func twoOf(t hoststepdup.Two) hostStepDupTwo {
	return hostStepDupTwo{A: natStrings(t.A), B: natStrings(t.B)}
}

func TestConsumeHandsOutSlicesOfTheirOwn(t *testing.T) {
	var cases []hostStepDupCase
	readVectors(t, "hoststepdup.json", &cases)
	if len(cases) == 0 {
		t.Fatal("no cases in hoststepdup.json")
	}
	for _, c := range cases {
		var d, k, p, cs hoststep.Log
		// the host's own `t`, which `CarryConsume` does not consume
		held := hoststep.Log{Log: nats(1, 2), Count: n(2)}
		var tw, sh hoststepdup.Two
		var dups, keeps [][]rt.Nat
		var pairs []hoststep.Log
		for _, e := range hostStepEvents(t, hostStepCase{Events: c.Events}) {
			dr := hoststepdup.StepDupConsume(d, e)
			d = dr.Fst
			dups = append(dups, dr.Snd)
			kr := hoststepdup.StepKeep(k, e)
			k = kr.Fst
			keeps = append(keeps, kr.Snd)
			pr := hoststepdup.PairConsume(p, e)
			p = pr.Fst
			pairs = append(pairs, pr.Snd)
			tw = hoststepdup.TwinConsume(tw, e)
			sh = hoststepdup.Shift(sh, e)
			// what a consuming function returns may be consumed in turn
			cr := hoststepdup.CarryConsume(cs, held, e)
			cs = cr.Fst
			eq(t, logOf(hoststep.StepResetConsume(cr.Snd, n(9))), c.Carried, c.Events)
		}
		eq(t, logOf(held), c.Held, c.Events)
		eq(t, logOf(cs), c.Carry, c.Events)
		at := c.Events
		eq(t, logOf(d), c.StepDup, at)
		eq(t, logOf(k), c.StepKeep, at)
		eq(t, logOf(p), c.Pair, at)
		for i := range c.Events {
			eq(t, natStrings(dups[i]), c.Dups[i], at)
			eq(t, natStrings(keeps[i]), c.Keeps[i], at)
			eq(t, logOf(pairs[i]), c.Pairs[i], at)
		}
		eq(t, twoOf(tw), c.Twin, at)
		eq(t, twoOf(sh), c.Shift, at)
	}
}
