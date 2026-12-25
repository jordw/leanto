// A map that a function has said yes of isn't gone through again; another one, and another function, is.
package main

import (
	"fmt"
	"os"
	"reflect"
	"runtime"
	"strings"
	"sync"
	"time"
	"weak"

	"leanto.gen/rt"
	api "leanto.gen/tests/fixtures/machine/refuses"
)

type Map = rt.Map[rt.Nat, api.Reason]

func build(lo, hi uint64) *Map {
	if lo >= hi {
		return nil
	}
	m := (lo + hi) / 2
	return &Map{Size: rt.NatOf(hi - lo), Key: rt.NatOf(m), Val: api.ReasonLate, Left: build(lo, m), Right: build(m+1, hi)}
}

// path is m with other nodes on the way to its leftmost, which f changes.
func path(m *Map, f func(*Map)) *Map {
	c := *m
	if m.Left == nil {
		f(&c)
	} else {
		c.Left = path(m.Left, f)
	}
	return &c
}
func must(what string, ok bool) {
	if !ok {
		fmt.Println("wrong:", what)
		os.Exit(1)
	}
}
func refused(m *Map) (no bool) {
	defer func() {
		s, ok := recover().(string)
		no = ok && strings.HasPrefix(s, "OnMap: x: expected ")
	}()
	api.OnMap(m)
	return false
}
func each(n int, f func()) time.Duration {
	t := time.Now()
	for range n {
		f()
	}
	return time.Since(t) / time.Duration(n)
}

func main() {
	const n = 50000
	fraud := func(m *Map) { m.Val = api.Reason(9) }
	m := build(0, n)
	first := each(1, func() { api.OnMap(m) })
	again := each(1000, func() { api.OnMap(m) })
	must(fmt.Sprintf("a map is gone through again: %v, and %v at first", again, first), again*20 < first)
	must("a map that was asked about is another one", reflect.DeepEqual(m, build(0, n)))
	next := path(m, func(*Map) {})
	must("a map with a new way to one entry is gone through", each(1, func() { api.OnMap(next) })*5 < first)

	// what a host makes of maps that were let through
	for range 3 {
		must("a wrong value below nodes let through", refused(path(m, fraud)) && refused(path(next, fraud)))
		must("a wrong value at the root", refused(&Map{Size: m.Size, Key: m.Key, Val: 9, Left: m.Left, Right: m.Right}))
		must("a small map with a wrong value", refused(&Map{Size: rt.NatOf(1), Val: 9}))
		must("a wrong map that says it is small", refused(&Map{Size: rt.NatOf(1), Val: api.ReasonLate, Left: path(m, fraud)}))
		must("a right one", !refused(m) && !refused(next) && !refused(nil))
	}

	// a yes is of the function that said it
	yes, no := func(*Map) bool { return true }, func(*Map) bool { return false }
	must("two functions", m.Asked(yes) && !m.Asked(no) && m.Asked(yes) && !m.Asked(no))

	// from many goroutines, maps that share places
	var all sync.WaitGroup
	for g := range 8 {
		all.Add(1)
		go func() {
			defer all.Done()
			for i := range 2000 {
				x := build(0, uint64(64+i%100+g))
				must("a right map, among others", !refused(x) && !refused(x) && !refused(m))
				must("a wrong map, among others", refused(path(x, fraud)))
			}
		}()
	}
	all.Wait()

	// no map is kept alive
	gone := func() weak.Pointer[Map] { x := build(0, 1000); api.OnMap(x); return weak.Make(x) }()
	runtime.GC()
	runtime.GC()
	must("a map is kept", gone.Value() == nil)
	runtime.KeepAlive(m)
	fmt.Printf("given: a map of %d entries takes %v at first, and %v again\n", n, first, again)
}
