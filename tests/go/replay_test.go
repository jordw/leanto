// Replays every suite of Fixtures.Replay (Fixtures/Replay/*.lean): each case
// runs in the generated code and must give the string Lean gave
// (tests/vectors/replay.json, from tests/vectors/Replay.lean).
package tests

import (
	"fmt"
	"slices"
	"testing"

	"leanto.gen/fixtures/replay/all"
	"leanto.gen/rt"
)

func TestReplay(t *testing.T) {
	var rows []struct{ Suite, Case, Result string }
	readVectors(t, "replay.json", &rows)
	var names []string
	for _, r := range rows {
		if !slices.Contains(names, r.Suite) {
			names = append(names, r.Suite)
		}
	}
	var got []string
	for _, suite := range all.Suites() {
		got = append(got, suite.Name)
		t.Run(suite.Name, func(t *testing.T) {
			var want []struct{ Suite, Case, Result string }
			for _, r := range rows {
				if r.Suite == suite.Name {
					want = append(want, r)
				}
			}
			for i, c := range suite.Cases {
				res := func() (s string) {
					defer func() {
						if e := recover(); e != nil {
							s = fmt.Sprint("panicked: ", e)
						}
					}()
					return c.Run(rt.Unit{})
				}()
				if i >= len(want) {
					t.Errorf("%s: got %s; Lean: no case", c.Name, res)
				} else if w := want[i]; w.Case != c.Name || w.Result != res {
					t.Errorf("%s: got %s; Lean: %s = %s", c.Name, res, w.Case, w.Result)
				}
			}
			if len(suite.Cases) != len(want) {
				t.Errorf("%d cases, Lean has %d", len(suite.Cases), len(want))
			}
		})
	}
	eq(t, got, names)
}
