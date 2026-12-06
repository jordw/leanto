// What a Go host passes to generated code (audit/go G10, G11, G14, G17,
// G18, G19; Fixtures/GoHost.lean): exported functions check strings,
// runes and unions in their arguments, nested too, and share (never
// copy or write) the slices they are passed; enums are sealed structs; maps are not comparable;
// recursion through a lambda never ends the process. Expected values are
// Lean's (tests/vectors/GoHost.lean).
package tests

import (
	"errors"
	"reflect"
	"strings"
	"testing"

	"leanto.gen/fixtures/gohost"
	"leanto.gen/rt"
)

func goHostVectors(t *testing.T) map[string]string {
	t.Helper()
	var cases []struct{ Which, Result string }
	readVectors(t, "gohost.json", &cases)
	out := map[string]string{}
	for _, c := range cases {
		out[c.Which] = c.Result
	}
	return out
}

func order() gohost.Order {
	return gohost.Order{Name: "o", Tags: []string{"a", "b"}, Color: gohost.ColorGreen,
		Shape: gohost.Shape_Circle{Label: "c", R: n(2)}, Note: rt.Some("n"), Initial: 'é'}
}

// panicsInvalid runs f and returns the *rt.InvalidValueError it panics with.
func panicsInvalid(t *testing.T, label string, f func()) *rt.InvalidValueError {
	t.Helper()
	var got *rt.InvalidValueError
	func() {
		defer func() {
			r := recover()
			if e, ok := r.(*rt.InvalidValueError); ok {
				got = e
			} else if r != nil {
				t.Errorf("%s: panicked with %v", label, r)
			}
		}()
		f()
	}()
	if got == nil {
		t.Errorf("%s: no *rt.InvalidValueError", label)
	}
	return got
}

// G18: a slice the result keeps is shared, not copied (an O(n) copy per
// call, samples/Go F1): generated code never writes a slice it did not
// make, and host code must not write one it passed (docs/go.md).
func TestGoHostSliceShared(t *testing.T) {
	v := goHostVectors(t)
	xs := nats(1, 2)
	l := gohost.Wrap(xs)
	if &l.Entries[0] != &xs[0] {
		t.Error("Wrap copied its argument")
	}
	eq(t, gohost.Total(l), natOf(v["total.wrap12"]))
	eq(t, xs, nats(1, 2))
	tags := []string{"a", "b"}
	o := order()
	o.Tags = tags
	tags[0] = "changed"
	eq(t, gohost.FirstTag(o), "changed") // the caller's own struct holds tags
}

// G14: invalid UTF-8 and non-scalar runes, at the top and nested.
func TestGoHostInvalidStrings(t *testing.T) {
	v := goHostVectors(t)
	eq(t, gohost.Utf8Info("aéb"), v["utf8Info"])
	eq(t, gohost.Describe(order()), v["describe"])
	eq(t, gohost.CharNat('𝄞'), natOf(v["charNat"]))
	e := panicsInvalid(t, "Utf8Info", func() { gohost.Utf8Info("a\xffb") })
	if e != nil && (e.Arg != "s" || !strings.Contains(e.Error(), "argument s")) {
		t.Errorf("Utf8Info: %v", e)
	}
	panicsInvalid(t, "CharNat(-1)", func() { gohost.CharNat(-1) })
	panicsInvalid(t, "CharNat(surrogate)", func() { gohost.CharNat(0xd800) })
	bad := []func(o *gohost.Order){
		func(o *gohost.Order) { o.Name = "\xff" },
		func(o *gohost.Order) { o.Tags = []string{"a", "\xc3"} },
		func(o *gohost.Order) { o.Note = rt.Some("\xed\xa0\x80") },
		func(o *gohost.Order) { o.Initial = 0x110000 },
		func(o *gohost.Order) { o.Shape = gohost.Shape_Circle{Label: "\xff"} },
		func(o *gohost.Order) { o.Shape = nil },
	}
	for i, f := range bad {
		o := order()
		f(&o)
		e := panicsInvalid(t, "Describe", func() { gohost.Describe(o) })
		if e != nil && e.Arg != "o" {
			t.Errorf("case %d: Arg %q", i, e.Arg)
		}
	}
	// a host function's results are checked where generated code calls it
	eq(t, strings.Join(gohost.MapNames(func(k rt.Nat) string { return k.Mul(n(2)).String() }, nats(1, 2, 3)), ","),
		v["mapNames"])
	panicsInvalid(t, "MapNames", func() {
		gohost.MapNames(func(rt.Nat) string { return "\xff" }, nats(1))
	})
}

// G10: enums are sealed structs: their zero value is the first
// constructor, and only the package's variables name the others.
func TestGoHostEnums(t *testing.T) {
	v := goHostVectors(t)
	var c gohost.Color
	eq(t, c, gohost.ColorRed)
	eq(t, gohost.ColorName(c), "red")
	eq(t, gohost.ColorBlue.String(), "blue")
	eq(t, gohost.Describe(gohost.Order{Shape: gohost.ShapeDot{}, Initial: 'a'}), v["describe.default"])
	if reflect.TypeOf(c).Kind() != reflect.Struct {
		t.Errorf("Color is a %v", reflect.TypeOf(c).Kind())
	}
	text := gohost.ColorCodec().Encode(gohost.ColorGreen)
	back, err := gohost.ColorCodec().Decode(text)
	if err != nil || back != gohost.ColorGreen {
		t.Errorf("Color codec: %s %v %v", text, back, err)
	}
}

// G19: the constructor Shape.circle is Shape_Circle (a type is ShapeCircle).
func TestGoHostNames(t *testing.T) {
	v := goHostVectors(t)
	eq(t, gohost.CircleArea(gohost.ShapeCircle{Radius: n(5)}), natOf(v["circleArea"]))
}

// G17: == on a HashMap does not compile (it would compare versions).
func TestGoHostMapNotComparable(t *testing.T) {
	if reflect.TypeOf(rt.HashMap[string, rt.Nat]{}).Comparable() {
		t.Errorf("rt.HashMap is comparable")
	}
}

// G11: recursion through a lambda continues on new goroutines (Lean's
// answer past one goroutine's chunk), and past rt.MaxDepth panics with a
// *rt.DepthError the host can recover from.
func TestGoHostDeepLambdaRecursion(t *testing.T) {
	v := goHostVectors(t)
	eq(t, gohost.PathDepth(n(10000)), natOf(v["pathDepth.10000"]))
	eq(t, gohost.PathDepth(n(100000)), natOf(v["pathDepth.100000"]))
	saved := rt.MaxDepth
	rt.MaxDepth = 20000
	defer func() { rt.MaxDepth = saved }()
	var got any
	func() {
		defer func() { got = recover() }()
		gohost.PathDepth(n(100000))
	}()
	var de *rt.DepthError
	if err, ok := got.(error); !ok || !errors.As(err, &de) {
		t.Errorf("PathDepth past MaxDepth: %v", got)
	}
}
