// Type classes (Fixtures/Classes.lean; port of tests/ts/classes.test.ts):
// dictionaries for user instances and generic functions, native code for
// builtin instances.
package tests

import (
	"testing"

	"leanto.gen/fixtures/classes"
	"leanto.gen/init/data/ord/basic"
	"leanto.gen/init/prelude"
)

func TestDerivedBEqOnAStructure(t *testing.T) {
	eq(t, classes.SameAmount(classes.Money{Cents: n(5)}, classes.Money{Cents: n(5)}), true)
	eq(t, classes.SameAmount(classes.Money{Cents: n(5)}, classes.Money{Cents: n(6)}), false)
}

func TestGenericFunctionWithABEqDictionary(t *testing.T) {
	m := func(c uint64) classes.Money { return classes.Money{Cents: n(c)} }
	eq(t, classes.CountMoney(m(1), []classes.Money{m(1), m(2), m(1)}), n(2))
	eq(t, classes.CountNat(n(3), nats(3, 3, 4)), n(2))
	// callers from Go pass the dictionary themselves
	beq := prelude.BEq[string]{Beq: func(a, b string) bool { return a == b }}
	eq(t, classes.CountEq(beq, "x", []string{"x", "y", "x"}), n(2))
}

func TestBuiltinInstancesMapToNativeCode(t *testing.T) {
	eq(t, classes.Total(nats(1, 2, 3)), n(6))
	eq(t, classes.Total(nil), n(0))
	eq(t, classes.Totals(nats(1, 2)), pair(n(6), nats(0, 2, 4)))
	eq(t, classes.HasSku([]string{"a", "b"}, "b"), true)
	eq(t, classes.HasSku([]string{"a", "b"}, "c"), false)
	eq(t, classes.Larger(n(3), n(7)), n(7))
	eq(t, []basic.Ordering{classes.Order(n(1), n(2)), classes.Order(n(2), n(2)), classes.Order(n(3), n(2))},
		[]basic.Ordering{basic.OrderingLt, basic.OrderingEq, basic.OrderingGt})
}
