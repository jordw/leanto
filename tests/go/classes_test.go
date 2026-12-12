// Type classes (Fixtures/Classes.lean; port of tests/ts/classes.test.ts):
// host code passes a dictionary of its own to a generic function. The
// functions' results on Lean values are Lean's, replayed in every language
// (Fixtures/Replay/Classes.lean).
package tests

import (
	"testing"

	"leanto.gen/fixtures/classes"
	"leanto.gen/lean"
)

func TestHostCodePassesTheBEqDictionaryItself(t *testing.T) {
	beq := lean.BEq[string]{Beq: func(a, b string) bool { return a == b }}
	eq(t, classes.CountEq(beq, "x", []string{"x", "y", "x"}), n(2))
}
