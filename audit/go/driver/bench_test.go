package audit

import (
	"math/big"
	"strconv"
	"strings"
	"testing"

	"leanto.gen/rt"
)

var sink any

// P1: Nat.String on small values goes through fmt.Sprint (reflection).
func BenchmarkNatStringSmall(b *testing.B) {
	n := rt.NatOf(1234567)
	for range b.N {
		sink = n.String()
	}
}

func BenchmarkStrconvSmall(b *testing.B) {
	for range b.N {
		sink = strconv.FormatUint(1234567, 10)
	}
}

// P2: arithmetic on big values: every operation converts both operands from
// their byte strings into new big.Ints and the result back.
func fibNat(n int) rt.Nat {
	a, c := rt.NatOf(0), rt.NatOf(1)
	for range n {
		a, c = c, a.Add(c)
	}
	return a
}

func fibBig(n int) *big.Int {
	a, c := big.NewInt(0), big.NewInt(1)
	for range n {
		a.Add(a, c)
		a, c = c, a
	}
	return a
}

func BenchmarkFibNat20000(b *testing.B) {
	for range b.N {
		sink = fibNat(20000)
	}
}

func BenchmarkFibBig20000(b *testing.B) {
	for range b.N {
		sink = fibBig(20000)
	}
}

// P3: UInt64.ofNat / Low64 of a big Nat copies the whole magnitude.
func BenchmarkLow64Big(b *testing.B) {
	n := rt.NatFromString("1" + strings.Repeat("0", 100000))
	b.ResetTimer()
	for range b.N {
		sink = n.Low64()
	}
}

// P4: map reads take the version line's lock.
func BenchmarkMapGet(b *testing.B) {
	m := rt.EmptyMap[rt.Nat, rt.Nat]()
	for i := range 1000 {
		m = m.Insert(rt.NatOf(uint64(i)), rt.NatOf(uint64(i)))
	}
	b.ResetTimer()
	for i := range b.N {
		sink = m.GetD(rt.NatOf(uint64(i%1000)), rt.NatOf(0))
	}
}

func BenchmarkGoMapGet(b *testing.B) {
	m := map[rt.Nat]rt.Nat{}
	for i := range 1000 {
		m[rt.NatOf(uint64(i))] = rt.NatOf(uint64(i))
	}
	b.ResetTimer()
	for i := range b.N {
		sink = m[rt.NatOf(uint64(i%1000))]
	}
}

// P5: codecs are rebuilt for every value they encode.
func BenchmarkEncodeListOfLists(b *testing.B) {
	xs := make([][]rt.Nat, 1000)
	for i := range xs {
		xs[i] = []rt.Nat{rt.NatOf(1), rt.NatOf(2)}
	}
	c := rt.ListCodec(rt.ListCodec(rt.NatCodec()))
	b.ResetTimer()
	for range b.N {
		sink = c.Encode(xs)
	}
}
