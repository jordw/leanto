// Differential fuzz driver (Go, Pricing): see driver.mts for the protocol.
package main

import (
	"encoding/json"
	"fmt"
	"os"
	"reflect"
	"strings"

	pricing "leanto.gen/tests/fixtures/small/fixtures/pricing"
	rt "leanto.gen/rt"
)

type Case struct {
	Fn   string            `json:"fn"`
	Args []json.RawMessage `json:"args"`
	Want json.RawMessage   `json:"want"`
}

// Host twins (Leanto/Frontend/HostTwin.lean): Allocate takes and returns a
// []rt.Nat where Lean has a list; Instalments returns []rt.Int.
func natList(xs []string) []rt.Nat {
	out := make([]rt.Nat, len(xs))
	for i, s := range xs {
		out[i] = rt.NatFromString(s)
	}
	return out
}
func encList(l []rt.Nat) []string {
	out := []string{}
	for _, x := range l {
		out = append(out, x.String())
	}
	return out
}
func encIntList(l []rt.Int) []string {
	out := []string{}
	for _, x := range l {
		out = append(out, x.String())
	}
	return out
}

func main() {
	data, _ := os.ReadFile(os.Args[1])
	bad, n := 0, 0
	for _, line := range strings.Split(strings.TrimSpace(string(data)), "\n") {
		if line == "" {
			continue
		}
		var c Case
		if err := json.Unmarshal([]byte(line), &c); err != nil {
			panic(err)
		}
		var got any
		strs := func() []string { var s []string; _ = json.Unmarshal(c.Args[1], &s); return s }
		switch c.Fn {
		case "basisPoints":
			var a, b string
			_ = json.Unmarshal(c.Args[0], &a)
			_ = json.Unmarshal(c.Args[1], &b)
			got = pricing.BasisPoints(rt.NatFromString(a), rt.NatFromString(b)).String()
		case "allocate":
			var a string
			_ = json.Unmarshal(c.Args[0], &a)
			got = encList(pricing.Allocate(rt.NatFromString(a), natList(strs())))
		case "instalments":
			var a, b string
			_ = json.Unmarshal(c.Args[0], &a)
			_ = json.Unmarshal(c.Args[1], &b)
			got = encIntList(pricing.Instalments(rt.IntFromString(a), rt.NatFromString(b)))
		default:
			continue // Billing's cases: the Billing driver compares them
		}
		n++
		gb, _ := json.Marshal(got)
		var wantAny any
		_ = json.Unmarshal(c.Want, &wantAny)
		var gotAny any
		_ = json.Unmarshal(gb, &gotAny)
		want := strings.TrimSpace(string(c.Want))
		if !reflect.DeepEqual(gotAny, wantAny) {
			bad++
			if bad <= 5 {
				fmt.Println("DIFF", c.Fn, string(c.Args[0]), "got", string(gb), "Lean", want)
			}
		}
	}
	fmt.Printf("fuzz-go-pricing: %d of %d agree with Lean\n", n-bad, n)
	if bad > 0 {
		os.Exit(1)
	}
}
