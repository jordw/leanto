// Regressions found by the VERINA corpus and by code reviews
// (Fixtures/Regress.lean): what a host sees beyond the results, which
// Fixtures/Replay/Regress.lean checks in every language (replay_test.go).
package tests

import (
	"io"
	"os"
	"strings"
	"testing"

	"leanto.gen/fixtures/regress"
	"leanto.gen/rt"
)

// stderrOf runs f with os.Stderr captured and returns the lines it printed.
func stderrOf(t *testing.T, f func()) []string {
	t.Helper()
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	orig := os.Stderr
	os.Stderr = w
	f()
	os.Stderr = orig
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	out, err := io.ReadAll(r)
	if err != nil {
		t.Fatal(err)
	}
	if len(out) == 0 {
		return nil
	}
	return strings.Split(strings.TrimSuffix(string(out), "\n"), "\n")
}

func TestBangAccessorsPrintLeansPanicMessage(t *testing.T) {
	msgs := stderrOf(t, func() {
		regress.BangList(nats(1, 2), n(5))
		regress.BangArr(nats(1, 2), n(5))
		regress.EraseBang(nats(1, 2), n(5))
		regress.SetBang(nats(1, 2), n(5))
	})
	eq(t, msgs, []string{"PANIC at List.get!Internal Init.GetElem:333:18: invalid index", "Error: index out of bounds", "PANIC at Array.eraseIdx! Init.Data.Array.Basic:1874:47: invalid index", "Error: index out of bounds"})
	msgs = stderrOf(t, func() {
		regress.BangList(nats(1, 2), n(1))
		regress.BangArr(nats(1, 2), n(0))
		regress.EraseBang(nats(1, 2), n(0))
		regress.SetBang(nats(1, 2), n(1))
	})
	eq(t, len(msgs), 0)
}

// Host slices: an update leaves its argument as it was, and nil is the empty
// list (the results themselves: Fixtures/Replay/Regress.lean).
func TestHostSlicesAreArgumentsOnly(t *testing.T) {
	a := [][]rt.Nat{nats(1, 2), nats(3, 4)}
	regress.SetCell(a, n(1), n(0), n(9))
	regress.SetCell(a, n(5), n(0), n(9))
	eq(t, a, [][]rt.Nat{nats(1, 2), nats(3, 4)}, "unchanged")
	eq(t, regress.FirstOdd(nil), regress.FirstOdd([]rt.Int{}))
	eq(t, regress.SameList(nil, nil), regress.SameList([]rt.Int{}, []rt.Int{}))
	eq(t, regress.IsSublist(nil, nil), regress.IsSublist([]rt.Int{}, []rt.Int{}))
}
