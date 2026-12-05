package audit

import (
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"reflect"
	"runtime"
	"strings"
	"sync"
	"testing"
	"time"

	"leanto.gen/lean"
	"leanto.gen/probe/alias"
	"leanto.gen/probe/host"
	"leanto.gen/rt"
)

// G1: the zero value of a struct with an enum or union field (what `var o
// host.Order` or a missing field in a host literal gives) encodes to text
// that is not JSON, without an error.
// Fixed (REPORT.md G4): TryEncode returns an *rt.InvalidValueError.
func TestZeroValueEncode(t *testing.T) {
	var o host.Order
	text, err := host.OrderCodec().TryEncode(o)
	t.Logf("TryEncode(host.Order{}) = %q, %v", text, err)
	if err == nil {
		t.Errorf("the zero Order encoded without an error")
	}
}

// G2: an enum value that is no constructor encodes silently.
// Fixed (REPORT.md G4): TryEncode returns an *rt.InvalidValueError.
func TestInvalidEnumEncode(t *testing.T) {
	text, err := host.ColorCodec().TryEncode(host.Color("purple"))
	t.Logf("TryEncode(Color(\"purple\")) = %q, %v", text, err)
	if err == nil {
		t.Errorf("Encode accepted a Color that Decode rejects")
	}
}

// G3: a nil union (zero value) reaching generated code: an opaque panic.
func TestNilUnionPanics(t *testing.T) {
	defer func() {
		r := recover()
		t.Logf("Describe(Order{Color: ColorRed}) panicked with: %v", r)
		if r == rt.ErrUnreachable {
			t.Errorf("a host mistake (nil Shape) reports %q", rt.ErrUnreachable)
		}
	}()
	host.Describe(host.Order{Color: host.ColorRed})
}

// G4: invalid UTF-8 from the host is not a Lean String; generated code
// accepts it and breaks Lean facts: utf8ByteSize = sum of utf8Size of toList.
func TestInvalidUTF8(t *testing.T) {
	got := host.StrInfo("a\xffb")
	t.Logf("StrInfo(\"a\\xffb\") = %q (Lean: impossible input; on valid text the 2nd and 3rd agree)", got)
	f := strings.Fields(got)
	if f[1] != f[2] {
		t.Errorf("utf8ByteSize %s != sum of utf8Size over toList %s", f[1], f[2])
	}
	enc, err := rt.StringCodec().TryEncode("a\xffb")
	t.Logf("StringCodec().TryEncode(\"a\\xffb\") = %q, %v (G4: an error, was silently U+FFFD)", enc, err)
}

// G5: a rune that is not a Unicode scalar value passed as a Char.
func TestInvalidChar(t *testing.T) {
	for _, c := range []rune{0xD800, 0x110000, -1} {
		got := host.CharInfo(c)
		enc, err := rt.CharCodec().TryEncode(c)
		t.Logf("CharInfo(%#x) = %q, TryEncode = %q, %v", c, got, enc, err)
		if err == nil {
			t.Errorf("CharCodec encodes %#x", c)
		}
	}
}

// G6: the host keeps its slice and changes it after the call: the "immutable"
// Lean value returned earlier changes with it.
func TestHostMutatesSlice(t *testing.T) {
	xs := []rt.Nat{rt.NatOf(1), rt.NatOf(2)}
	l := host.Wrap(xs)
	before := host.Total(l)
	xs[0] = rt.NatOf(100)
	after := host.Total(l)
	t.Logf("Total before %v, after the host wrote xs[0]: %v (N stays %v)", before, after, l.N)
	if before != after {
		t.Errorf("a Lean value changed after it was returned (no defensive copy, no doc)")
	}
}

func nested(depth int) string {
	return strings.Repeat(`{"tag":"mk","kids":[`, depth) + strings.Repeat(`]}`, depth)
}

// G7: decoding a deeply nested (valid) value is quadratic: each level builds
// its JSON path eagerly ($.kids[0].kids[0]...).
func TestDeepDecodeQuadratic(t *testing.T) {
	var prev time.Duration
	for _, d := range []int{2500, 5000, 10000, 20000} {
		text := nested(d)
		start := time.Now()
		if _, err := host.NodeCodec().Decode(text); err != nil {
			t.Fatal(err)
		}
		el := time.Since(start)
		var ms runtime.MemStats
		runtime.ReadMemStats(&ms)
		t.Logf("  heap in use after: %d MB, total allocated so far: %d MB, from the OS: %d MB", ms.HeapInuse>>20, ms.TotalAlloc>>20, ms.Sys>>20)
		ratio := 0.0
		if prev > 0 {
			ratio = float64(el) / float64(prev)
		}
		t.Logf("depth %6d (%7d bytes): %v (x%.1f)", d, len(text), el, ratio)
		prev = el
	}
}

// G8: hostile nesting kills the process: Go's stack limit is a fatal error,
// not a panic, so Decode cannot return a DecodeError. Run in a child process.
func TestDeepParseCrash(t *testing.T) {
	if os.Getenv("AUDIT_CHILD") == "1" {
		n := 50_000_000
		if v := os.Getenv("AUDIT_DEPTH"); v != "" {
			fmt.Sscan(v, &n)
		}
		text := strings.Repeat("[", n)
		_, err := rt.ListCodec(rt.NatCodec()).Decode(text)
		fmt.Println("returned:", err)
		return
	}
	cmd := exec.Command(os.Args[0], "-test.run=TestDeepParseCrash$")
	cmd.Env = append(os.Environ(), "AUDIT_CHILD=1")
	out, err := cmd.CombinedOutput()
	head := string(out)
	if i := strings.Index(head, "\n\n"); i > 0 {
		head = head[:i]
	}
	t.Logf("child: err=%v\n%s", err, head)
	if err != nil {
		t.Errorf("Decode of 50 MB of '[' crashed the process instead of returning a DecodeError")
	}
}

// G8b: the smallest such input, found by bisection (run by hand):
// AUDIT_CHILD=1 AUDIT_DEPTH=n go test -run 'TestDeepParseCrash$'

// G9: a huge Nat literal: decoding is quadratic in the digits (big.Int SetString).
func TestBigNatDecode(t *testing.T) {
	for _, n := range []int{100_000, 200_000, 400_000} {
		text := `"` + "9" + strings.Repeat("7", n-1) + `"`
		start := time.Now()
		if _, err := rt.NatCodec().Decode(text); err != nil {
			t.Fatal(err)
		}
		t.Logf("%7d digits: %v", n, time.Since(start))
	}
}

// G10: maps are shared between goroutines "as any immutable value": the race
// detector must stay quiet (run with -race).
func TestMapRace(t *testing.T) {
	m := rt.EmptyMap[rt.Nat, rt.Nat]()
	for i := range 100 {
		m = host.Bump(m, rt.NatOf(uint64(i)))
	}
	var wg sync.WaitGroup
	for g := range 8 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			mine := m
			for i := range 2000 {
				mine = host.Bump(mine, rt.NatOf(uint64(i%50+g)))
				_ = host.GetK(m, rt.NatOf(uint64(i%100)))
			}
		}()
	}
	wg.Wait()
	for i := range 100 {
		if host.GetK(m, rt.NatOf(uint64(i))) != rt.NatOf(1) {
			t.Fatalf("old version changed at %d", i)
		}
	}
}

// G11: host slices with spare capacity: exported functions must not write
// past their length (Own.lean's host-boundary rule).
func TestSpareCapacity(t *testing.T) {
	back := make([]rt.Nat, 2, 16)
	back[0], back[1] = rt.NatOf(1), rt.NatOf(2)
	full := back[:16]
	for i := 2; i < 16; i++ {
		full[i] = rt.NatOf(1000)
	}
	a := alias.PushAll(back, rt.NatOf(3))
	b := alias.PushAll(back, rt.NatOf(5))
	s1 := alias.StepMany(alias.St{Log: back}, rt.NatOf(2))
	s2 := alias.StepMany(alias.St{Log: back}, rt.NatOf(4))
	for i := 2; i < 16; i++ {
		if full[i] != rt.NatOf(1000) {
			t.Fatalf("host backing array written at %d", i)
		}
	}
	t.Logf("%v %v %v %v", a, b, s1.Log, s2.Log)
	if len(a) != 5 || len(b) != 7 || len(s1.Log) != 4 || len(s2.Log) != 6 || a[4] != rt.NatOf(2) || s1.Log[3] != rt.NatOf(1) {
		t.Errorf("wrong results")
	}
}

// G12: Go hosts reach for encoding/json first. rt.Nat, rt.Int, rt.Option and
// rt.HashMap have only unexported fields and no MarshalJSON: they marshal to
// {} without an error, and unmarshal to zero.
func TestEncodingJSON(t *testing.T) {
	type wire struct {
		N rt.Nat
		O rt.Option[string]
		M rt.HashMap[rt.Nat, rt.Nat]
	}
	v := wire{N: rt.NatOf(42), O: rt.Some("x"), M: host.Bump(rt.EmptyMap[rt.Nat, rt.Nat](), rt.NatOf(1))}
	b, err := json.Marshal(v)
	t.Logf("json.Marshal = %s, err = %v", b, err)
	var back wire
	err = json.Unmarshal(b, &back)
	t.Logf("json.Unmarshal back: N=%v O=%v M=%v, err = %v", back.N, back.O, back.M, err)
	if back.N != v.N {
		t.Errorf("encoding/json silently loses rt.Nat (42 -> %v)", back.N)
	}
}

// G13: == and reflect.DeepEqual on values holding maps compare versions, not
// entries: equal Lean values are unequal in Go.
func TestMapEquality(t *testing.T) {
	a := host.Bump(rt.EmptyMap[rt.Nat, rt.Nat](), rt.NatOf(1))
	b := host.Bump(rt.EmptyMap[rt.Nat, rt.Nat](), rt.NatOf(1))
	t.Logf("a == b: %v, DeepEqual: %v, a.String() == b.String(): %v", a == b, reflect.DeepEqual(a, b), a.String() == b.String())
	if a != b {
		t.Errorf("two maps with the same entries are != (and Lean's == would say equal)")
	}
}

// G14: package lean holds Lean's library functions, exported because other
// generated packages use them; some update their argument in place (owned
// variants), so a host call writes into the host's slice.
func TestLeanPackageInPlace(t *testing.T) {
	back := []rt.Nat{rt.NatOf(1), rt.NatOf(1000), rt.NatOf(1000)}
	xs := back[:1]
	ys := lean.ArrayAppendListFoldl(xs, []rt.Nat{rt.NatOf(2), rt.NatOf(3)})
	t.Logf("ys = %v, host's backing array now %v", ys, back)
	if back[1] != rt.NatOf(1000) {
		t.Errorf("an exported function of package lean wrote past the host slice's length")
	}
}
