// Host code may keep the values it passes to generated functions: those are
// never updated in place (Leanto/Own.lean, "The boundary with host code";
// port of tests/ts/ownership.test.ts). A Go slice can have room past its
// length: an append in place would write there, where the host may look.
package tests

import (
	"testing"

	"leanto.gen/fixtures/aliasing"
	"leanto.gen/rt"
)

func holdInput() aliasing.Hold {
	return aliasing.Hold{Log: nats(1), Tags: []string{"t"}, N: n(0)}
}

func TestValuesTheHostPassesAreNotUpdatedInPlace(t *testing.T) {
	h := holdInput()
	a := aliasing.HoldRun(h, n(3))
	b := aliasing.HoldRun(h, n(3))
	eq(t, h, holdInput())
	eq(t, a, b)
	c := aliasing.HoldStep(a, n(9))
	eq(t, a, b)
	eq(t, aliasing.HoldStep(a, n(9)), c)
	eq(t, aliasing.HoldStep(h, n(9)), aliasing.HoldStep(holdInput(), n(9)))
	eq(t, h, holdInput())
}

func TestRoomPastTheLengthIsNotWritten(t *testing.T) {
	backing := make([]rt.Nat, 4)
	copy(backing, nats(1, 7, 7, 7))
	tags := make([]string, 1, 4)
	tags[0] = "t"
	h := aliasing.Hold{Log: backing[:1], Tags: tags, N: n(0)}
	a := aliasing.HoldRun(h, n(3))
	eq(t, backing, nats(1, 7, 7, 7))
	eq(t, tags[:4], []string{"t", "", "", ""})
	eq(t, a, aliasing.HoldRun(holdInput(), n(3)))
	s := aliasing.HoldStep(h, n(9))
	eq(t, backing, nats(1, 7, 7, 7))
	eq(t, s, aliasing.HoldStep(holdInput(), n(9)))
}

// The stacks of a recursion turned into a loop (rt.StackPop) clear the slot
// they pop: the backing array would otherwise keep the popped value, and
// everything it points to, alive until the loop returns.
func TestStackPopClearsItsSlot(t *testing.T) {
	a, b := 1, 2
	s := rt.StackPush(rt.StackPush([]*int{}, &a), &b)
	p := rt.StackPop(s)
	if len(p) != 1 || p[0] != &a || s[1] != nil {
		t.Errorf("StackPop left %v in the backing array", s[1])
	}
}
