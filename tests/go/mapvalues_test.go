// Arrays held in HashMap values (Fixtures/MapValues.lean): host code steps
// a map of rooms one event at a time and keeps what each call hands out (a
// room's old log, the old map); every value must stay as Lean says while
// later calls run (tests/vectors/MapValues.lean).
package tests

import (
	"testing"

	"leanto.gen/fixtures/mapvalues"
	"leanto.gen/rt"
)

type mapValuesCase struct {
	Events [][]string
	Rooms  [][]any
	N      string
	Peek   [][]any
	Peeks  [][]string
	Keep   [][]any
	Keeps  [][][]any
}

func mapValuesDump(d []rt.Pair[rt.Nat, []rt.Nat]) [][]any {
	out := [][]any{}
	for _, p := range d {
		xs := []any{}
		for _, x := range p.Snd {
			xs = append(xs, x.String())
		}
		out = append(out, []any{p.Fst.String(), xs})
	}
	return out
}

func TestMapValuesSteppedFromHostCode(t *testing.T) {
	var cases []mapValuesCase
	readVectors(t, "mapvalues.json", &cases)
	if len(cases) == 0 {
		t.Fatal("no cases in mapvalues.json")
	}
	for _, c := range cases {
		at := c.Events
		var evs []mapvalues.Ev
		s := mapvalues.Init()
		p, q := mapvalues.Init(), mapvalues.Init()
		var peeks [][]rt.Nat
		var keeps []rt.HashMap[rt.Nat, mapvalues.Room]
		for _, e := range c.Events {
			ev := mapvalues.MkEv(natOf(e[0]), natOf(e[1]), natOf(e[2]), natOf(e[3]))
			evs = append(evs, ev)
			s = mapvalues.Step(s, ev)
			if e[0] == "0" {
				pr := mapvalues.BookPeek(p, natOf(e[1]), natOf(e[3]))
				p = pr.Fst
				peeks = append(peeks, pr.Snd)
				kr := mapvalues.BookKeep(q, natOf(e[1]), natOf(e[3]))
				q = kr.Fst
				keeps = append(keeps, kr.Snd)
			}
		}
		eq(t, mapValuesDump(mapvalues.Dump(s)), c.Rooms, at)
		eq(t, s.N.String(), c.N, at)
		eq(t, mapValuesDump(mapvalues.Dump(mapvalues.Run(mapvalues.Init(), evs))), c.Rooms, at)
		eq(t, mapValuesDump(mapvalues.Dump(p)), c.Peek, at)
		for i, l := range peeks {
			eq(t, natStrings(l), c.Peeks[i], at)
		}
		eq(t, mapValuesDump(mapvalues.Dump(q)), c.Keep, at)
		for i, m := range keeps {
			eq(t, mapValuesDump(mapvalues.DumpMap(m)), c.Keeps[i], at)
		}
	}
}
