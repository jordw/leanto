// Differential fuzz driver (Go, Pricing): see driver.mts for the protocol.
package main

import (
	"encoding/json"
	"fmt"
	"os"
	"reflect"
	"strings"

	pricing "leanto.gen/small/fixtures/pricing"
	rt "leanto.gen/rt"
)

type Case struct {
	Fn   string            `json:"fn"`
	Args []json.RawMessage `json:"args"`
	Want json.RawMessage   `json:"want"`
}

func natList(xs []string) *rt.List[rt.Nat] {
	var l *rt.List[rt.Nat]
	for i := len(xs) - 1; i >= 0; i-- {
		l = rt.Cons(rt.NatFromString(xs[i]), l)
	}
	return l
}
func encList(l *rt.List[rt.Nat]) []string {
	out := []string{}
	for ; l != nil; l = l.Tail {
		out = append(out, l.Head.String())
	}
	return out
}
func encIntList(l *rt.List[rt.Int]) []string {
	out := []string{}
	for ; l != nil; l = l.Tail {
		out = append(out, l.Head.String())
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
		n++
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
			continue
		}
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
