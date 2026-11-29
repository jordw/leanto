// Observed-remove set (Examples/ORSet.lean; port of tests/ts/orset.test.ts):
// replicas, their operations and merges are generated from Lean. Every run
// must end with the replica states Lean computed (tests/vectors/orset.json,
// from tests/vectors/ORSet.lean).
package tests

import (
	"fmt"
	"reflect"
	"slices"
	"testing"

	"leanto.gen/examples/orset"
	"leanto.gen/rt"
)

type orsetRun struct {
	N   string `json:"n"`
	Ops []struct {
		Op, Replica, Elem, Dst, Src string
	} `json:"ops"`
	Replicas []struct {
		Elements []string `json:"elements"`
		Clock    string   `json:"clock"`
		Adds     string   `json:"adds"`
		Removed  string   `json:"removed"`
	} `json:"replicas"`
}

func TestGeneratedORSetReproducesEveryLeanRun(t *testing.T) {
	var runs []orsetRun
	readVectors(t, "orset.json", &runs)
	if len(runs) != 120 {
		t.Fatalf("%d runs", len(runs))
	}
	elems := []string{"a", "b", "c", "d", "", "é", "𝄞"}
	for k, r := range runs {
		ops := []orset.Op{}
		for _, o := range r.Ops {
			switch o.Op {
			case "add":
				ops = append(ops, orset.OpAdd{Replica: rt.NatFromString(o.Replica), Elem: o.Elem})
			case "remove":
				ops = append(ops, orset.OpRemove{Replica: rt.NatFromString(o.Replica), Elem: o.Elem})
			default:
				ops = append(ops, orset.OpMerge{Dst: rt.NatFromString(o.Dst), Src: rt.NatFromString(o.Src)})
			}
		}
		rs := orset.Run(rt.NatFromString(r.N), ops)
		if len(rs) != len(r.Replicas) {
			t.Fatalf("run %d: %d replicas", k, len(rs))
		}
		for i, x := range rs {
			want := r.Replicas[i]
			got := orset.StateElements(x.State).Keys()
			slices.Sort(got)
			exp := slices.Clone(want.Elements)
			slices.Sort(exp)
			if !reflect.DeepEqual(got, exp) && !(len(got) == 0 && len(exp) == 0) {
				t.Errorf("run %d replica %d: elements %v, want %v", k, i, got, exp)
			}
			if fmt.Sprint(x.Clock) != want.Clock || fmt.Sprint(x.State.Adds.Size()) != want.Adds ||
				fmt.Sprint(x.State.Removed.Size()) != want.Removed {
				t.Errorf("run %d replica %d: clock %v adds %v removed %v, want %v", k, i, x.Clock,
					x.State.Adds.Size(), x.State.Removed.Size(), want)
			}
			for _, e := range elems {
				if orset.StateContains(x.State, e) != slices.Contains(want.Elements, e) {
					t.Errorf("run %d replica %d: contains %q", k, i, e)
				}
			}
		}
	}
}
