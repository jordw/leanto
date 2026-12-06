// The memory case of `bin/test --perf` (tests/perf/versions.py): a host keeps
// version 0 of a 10-key map and applies 400,000 updates to the newest. Prints
// `updates<TAB>bytes live` (the heap after a GC) after 0, 100,000 and 400,000
// updates, with version 0 and the newest alive.
package main

import (
	"fmt"
	"runtime"

	"leanto.gen/rt"
)

func bump(m rt.HashMap[int, int], k int) rt.HashMap[int, int] { return m.Insert(k, m.GetD(k, 0)+1) }

func main() {
	var kept rt.HashMap[int, int]
	for k := range 10 {
		kept = bump(kept, k)
	}
	m := kept
	done := 0
	for _, n := range []int{0, 100_000, 400_000} {
		for i := done; i < n; i++ {
			m = bump(m, i%10)
		}
		done = n
		var s runtime.MemStats
		runtime.GC()
		runtime.GC()
		runtime.ReadMemStats(&s)
		fmt.Printf("%d\t%d\n", n, s.HeapAlloc)
	}
	for k := range 10 {
		if kept.GetD(k, 0) != 1 {
			panic("kept version changed")
		}
	}
	if m.GetD(3, 0) != 40_001 {
		panic("newest version wrong")
	}
	runtime.KeepAlive(m)
}
