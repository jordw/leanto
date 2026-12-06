// Map versions (HashMap) that host code keeps while it goes on updating the
// map (v0.4 plan item 13; TS audit #5). An update leaves the old version a
// note to undo it, and the line is cut every 2n + 16 notes, so a kept version
// costs O(n), not O(later updates) (memory: tests/perf/versions). Every kept
// version must still read its own entries: tests/vectors/mapversions.json,
// computed by Lean (tests/vectors/MapVersions.lean).
package tests

import (
	"cmp"
	"slices"
	"strconv"
	"testing"

	"leanto.gen/rt"
)

type mapVersionsVectors struct {
	Ops      [][2]*string
	Versions [][][2]string
	Branches []struct {
		I       string
		Entries [][2]string
	}
	Bump struct {
		Bumps       string
		Kept, Final [][2]string
	}
}

func mvInt(t *testing.T, s string) int {
	t.Helper()
	i, err := strconv.Atoi(s)
	if err != nil {
		t.Fatal(err)
	}
	return i
}

func mvEntries(m rt.HashMap[int, int]) [][2]string {
	ps := m.ToList()
	slices.SortFunc(ps, func(a, b rt.Pair[int, int]) int { return cmp.Compare(a.Fst, b.Fst) })
	out := [][2]string{}
	for _, p := range ps {
		out = append(out, [2]string{strconv.Itoa(p.Fst), strconv.Itoa(p.Snd)})
	}
	return out
}

func mvVersions(t *testing.T) (mapVersionsVectors, []rt.HashMap[int, int]) {
	var v mapVersionsVectors
	readVectors(t, "mapversions.json", &v)
	var m rt.HashMap[int, int]
	var vs []rt.HashMap[int, int]
	for _, o := range v.Ops {
		if o[1] == nil {
			m = m.Erase(mvInt(t, *o[0]))
		} else {
			m = m.Insert(mvInt(t, *o[0]), mvInt(t, *o[1]))
		}
		vs = append(vs, m)
	}
	return v, vs
}

func TestMapVersionsEveryKeptVersionReadsItsEntries(t *testing.T) {
	v, vs := mvVersions(t)
	check := func(i int) {
		if got := mvEntries(vs[i]); !slices.Equal(got, v.Versions[i]) {
			t.Fatalf("version %d: got %v, Lean %v", i, got, v.Versions[i])
		}
	}
	// newest first, then oldest first: both orders rebuild through notes
	half := len(vs) / 2
	for i := len(vs) - 1; i >= half; i-- {
		check(i)
	}
	for i := range half {
		check(i)
	}
}

func TestMapVersionsAnOldVersionUpdatesAfterTheNewestMovedOn(t *testing.T) {
	v, vs := mvVersions(t)
	for _, b := range v.Branches {
		i := mvInt(t, b.I)
		if got := mvEntries(vs[i].Insert(99, i)); !slices.Equal(got, b.Entries) {
			t.Fatalf("version %d with 99: got %v, Lean %v", i, got, b.Entries)
		}
	}
}

func TestMapVersionsAKeptVersionAfterManyUpdates(t *testing.T) {
	var v mapVersionsVectors
	readVectors(t, "mapversions.json", &v)
	bump := func(m rt.HashMap[int, int], k int) rt.HashMap[int, int] { return m.Insert(k, m.GetD(k, 0)+1) }
	var kept rt.HashMap[int, int]
	for k := range 10 {
		kept = bump(kept, k)
	}
	m := kept
	for i := range mvInt(t, v.Bump.Bumps) {
		m = bump(m, i%10)
	}
	if got := mvEntries(m); !slices.Equal(got, v.Bump.Final) {
		t.Errorf("newest: got %v, Lean %v", got, v.Bump.Final)
	}
	if got := mvEntries(kept); !slices.Equal(got, v.Bump.Kept) {
		t.Errorf("kept: got %v, Lean %v", got, v.Bump.Kept)
	}
}
