// What host code sees of the generated Go for Examples/ and
// Fixtures/Spike.lean. Results are Lean's, replayed in every language
// (Fixtures/Replay/Cart.lean, Fixtures/Replay/Spike.lean); this file checks
// only what a replayed case cannot.
package tests

import (
	"testing"

	"leanto.gen/fixtures/spike"
	"leanto.gen/rt"
)

func TestSelfTailRecursionOverAHostBuiltListRunsAsALoop(t *testing.T) {
	// 10^6 elements: a loop that copied the tail each step would never finish
	xs := make([]rt.Nat, 1_000_000)
	for i := range xs {
		xs[i] = n(uint64(i))
	}
	_ = spike.SumAcc(xs, n(0))
	_ = spike.LastOr(n(0), xs)
}
