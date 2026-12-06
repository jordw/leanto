// The scaling benchmarks (Fixtures/Perf.lean) timed in Go for
// `bin/test --perf` (port of tests/ts/perf.ts): prints
// `bench<TAB>n<TAB>seconds per call` for every size in tests/perf/benches.tsv.
package main

import (
	"fmt"
	"os"
	"slices"
	"strconv"
	"strings"
	"time"

	"leanto.gen/fixtures/cases"
	"leanto.gen/fixtures/hoststep"
	"leanto.gen/rt"
)

// hostBenches are the benchmarks host code drives itself: `perf.hostStep`,
// a state machine fed one event per call through its consuming entry point
// (Lean's `perf.hostStep` is the same loop inside Lean).
var hostBenches = map[string]func(n int) int{
	"hostStep": func(n int) int {
		var s hoststep.Log
		for i := 1; i <= n; i++ {
			s = hoststep.StepConsume(s, rt.NatOf(uint64(i)))
		}
		c, _ := s.Count.Uint64()
		return len(s.Log) + int(c)
	},
}

// sample is seconds per call: calls repeated for at least 20 ms.
func sample(w string, n int) float64 {
	start := time.Now()
	k := 0
	sink := 0
	host := hostBenches[w]
	for k == 0 || time.Since(start) < 20*time.Millisecond {
		if host != nil {
			sink += host(n)
		} else {
			sink += len(cases.Run("perf."+w, strconv.Itoa(n)))
		}
		k++
	}
	if sink == 0 {
		fmt.Fprintf(os.Stderr, "%s: empty result\n", w)
	}
	return time.Since(start).Seconds() / float64(k)
}

func median3(w string, n int) float64 {
	xs := []float64{sample(w, n), sample(w, n), sample(w, n)}
	slices.Sort(xs)
	return xs[1]
}

func main() {
	path := "../perf/benches.tsv"
	if len(os.Args) > 1 {
		path = os.Args[1]
	}
	data, err := os.ReadFile(path)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	for _, line := range strings.Split(string(data), "\n") {
		if strings.HasPrefix(line, "#") || strings.TrimSpace(line) == "" {
			continue
		}
		w, sizes, _ := strings.Cut(line, "\t")
		var ns []int
		for _, s := range strings.Fields(sizes) {
			n, err := strconv.Atoi(s)
			if err != nil {
				fmt.Fprintln(os.Stderr, err)
				os.Exit(1)
			}
			ns = append(ns, n)
		}
		// warm up for 0.3 s at the smallest size
		for t0 := time.Now(); time.Since(t0) < 300*time.Millisecond; {
			sample(w, ns[0])
		}
		for _, n := range ns {
			t := median3(w, n)
			fmt.Printf("%s\t%d\t%g\n", w, n, t)
			if t > 2 {
				break
			}
		}
	}
}
