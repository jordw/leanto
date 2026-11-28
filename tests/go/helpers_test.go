// Ports of tests/ts/*.test.ts (same expected values) for the generated Go in
// gen/ (a snapshot of `leanto gen Examples --to go`), plus the conformance
// vectors in tests/vectors/, which Lean computed.
package tests

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"testing"

	"leanto.gen/rt"
)

func n(v uint64) rt.Nat { return rt.NatOf(v) }

func z(v int64) rt.Int { return rt.IntOf(v) }

func nats(vs ...uint64) []rt.Nat {
	out := make([]rt.Nat, len(vs))
	for i, v := range vs {
		out[i] = rt.NatOf(v)
	}
	return out
}

func pair[A, B any](a A, b B) rt.Pair[A, B] { return rt.PairOf(a, b) }

// eq compares values by their printed form, in which nil and empty slices
// are the same list (the generated code uses both).
func eq[T any](t *testing.T, got, want T, msg ...any) {
	t.Helper()
	if g, w := fmt.Sprint(got), fmt.Sprint(want); g != w {
		t.Errorf("%sgot %s, want %s", prefix(msg), g, w)
	}
}

func prefix(msg []any) string {
	if len(msg) == 0 {
		return ""
	}
	return fmt.Sprint(msg...) + ": "
}

// sameJSON compares a summary with the JSON Lean wrote.
func sameJSON(t *testing.T, got any, want map[string]any, msg string) {
	t.Helper()
	b, err := json.Marshal(got)
	if err != nil {
		t.Fatal(err)
	}
	var g map[string]any
	if err := json.Unmarshal(b, &g); err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(g, want) {
		t.Errorf("%s:\n got %v\nwant %v", msg, g, want)
	}
}

func readVectors(t *testing.T, name string, into any) {
	t.Helper()
	b, err := os.ReadFile(filepath.Join("..", "vectors", name))
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(b, into); err != nil {
		t.Fatal(err)
	}
}

func natOf(s string) rt.Nat { return rt.NatFromString(s) }

func u64Of(s string) uint64 {
	v, ok := natOf(s).Uint64()
	if !ok {
		panic(s)
	}
	return v
}
