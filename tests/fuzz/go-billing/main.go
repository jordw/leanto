// Differential fuzz driver (Go, Billing.Calendar): see driver.mts.
package main

import (
	"encoding/json"
	"fmt"
	"os"
	"reflect"
	"strings"

	billing "leanto.gen/billing"
	rt "leanto.gen/rt"
)

type Case struct {
	Fn   string            `json:"fn"`
	Args []json.RawMessage `json:"args"`
	Want json.RawMessage   `json:"want"`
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
		s0 := func() string { var s string; _ = json.Unmarshal(c.Args[0], &s); return s }
		s1 := func() string { var s string; _ = json.Unmarshal(c.Args[1], &s); return s }
		switch c.Fn {
		case "isLeap":
			got = billing.IsLeap(rt.NatFromString(s0()))
		case "daysInMonth":
			got = billing.DaysInMonth(rt.NatFromString(s0()), rt.NatFromString(s1())).String()
		case "parseDigits":
			if v := billing.ParseDigits(s0()); v == nil {
				got = nil
			} else {
				got = v.String()
			}
		default:
			continue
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
				fmt.Println("DIFF", c.Fn, "got", string(gb), "Lean", want)
			}
		}
	}
	fmt.Printf("fuzz-go-billing: %d of %d agree with Lean\n", n-bad, n)
	if bad > 0 {
		os.Exit(1)
	}
}
