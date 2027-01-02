package rt

import (
	"math/rand"
	"slices"
	"sync"
	"testing"
)

// Lists of characters, checked against slices: every list made so far keeps
// its elements whatever is made from it later.
func TestChars(t *testing.T) {
	alphabet := []rune("ab,.é€😀\x00\u07ff\uffff")
	rnd := rand.New(rand.NewSource(1))
	lists, want := []Chars{{}}, [][]rune{nil}
	add := func(l Chars, w []rune) { lists, want = append(lists, l), append(want, w) }
	for range 20000 {
		i, j := rnd.Intn(len(lists)), rnd.Intn(len(lists))
		if rnd.Intn(3) > 0 {
			i = len(lists) - 1 // mostly the newest, so that lists get long
		}
		l, w := lists[i], want[i]
		switch k := rnd.Intn(12); {
		case k < 8:
			c := alphabet[rnd.Intn(len(alphabet))]
			add(ConsChar(c, l), slices.Concat([]rune{c}, w))
		case k == 8 && !l.IsEmpty():
			add(l.Tail(), w[1:])
		case k == 9 && len(w)+len(want[j]) < 2000:
			r := slices.Clone(w)
			slices.Reverse(r)
			add(ReverseCharsOnto(l, lists[j]), slices.Concat(r, want[j]))
		case k == 10:
			add(StrChars(string(w)), w)
		case k == 11:
			add(CharsOf(w...), w)
		}
	}
	for i, l := range lists {
		if StrOfChars(l) != string(want[i]) {
			t.Fatalf("list %d is %q, not %q", i, StrOfChars(l), string(want[i]))
		}
		var got []rune
		for ; !l.IsEmpty(); l = l.Tail() {
			got = append(got, l.Head())
		}
		if !slices.Equal(got, want[i]) {
			t.Fatalf("list %d reads %q, not %q", i, string(got), string(want[i]))
		}
	}
}

// Many goroutines putting characters in front of the same list.
func TestCharsShared(t *testing.T) {
	for range 200 {
		l := ConsChar('x', Chars{})
		var wg sync.WaitGroup
		for g := range 8 {
			wg.Add(1)
			go func() {
				defer wg.Done()
				k, want := l, "x"
				for range 100 {
					k, want = ConsChar(rune('a'+g), k), string(rune('a'+g))+want
				}
				if StrOfChars(k) != want {
					t.Errorf("%q", StrOfChars(k))
				}
			}()
		}
		wg.Wait()
	}
}
