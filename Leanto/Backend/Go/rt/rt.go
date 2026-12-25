// Package rt is what generated Go calls: the types of Lean's data, and one
// function per operation that has no operator of its own. `gop`
// (Leanto/Backend/Go/GoOps.lean) says what each operation does, and proves that equal to
// the operation of Leanto/Core/Core.lean. Nothing here changes a value it was given.
package rt

import (
	"reflect"
	"sync/atomic"
	"unicode/utf8"
	"unsafe"
	"weak"
)

// List is a list: nil is empty.
type List[T any] struct {
	Head T
	Tail *List[T]
}

// Cons is the list of head, then tail.
func Cons[T any](head T, tail *List[T]) *List[T] { return &List[T]{head, tail} }

// Some is an optional value that is there; nil is one that is not.
func Some[T any](v T) *T {
	p := new(T)
	*p = v
	return p
}

// Pair is two values.
type Pair[A, B any] struct {
	A A
	B B
}

func PairOf[A, B any](a A, b B) Pair[A, B] { return Pair[A, B]{a, b} }

// Map is a map, a balanced tree: nil is empty. Its functions are generated
// from Leanto/Core/Lib.lean.
type Map[K, V any] struct {
	Size  Nat
	Key   K
	Val   V
	Left  *Map[K, V]
	Right *Map[K, V]
}

// A yes is a map, as a weak pointer, and the function that said yes of it: two
// types of Lean's can be one of Go's.
type yes struct {
	of any
	is uintptr
}

// asked is what Asked had a yes for, each at a place by its address. It keeps
// no map alive, and two that share a place are asked about in turn.
var asked [4096]atomic.Pointer[yes]

// Asked reports whether is(m), which it doesn't ask twice of a map of 64
// entries or more, nor of the parts of that size: of a map with a new entry,
// only what is new is gone through. No map is changed after it is made.
func (m *Map[K, V]) Asked(is func(*Map[K, V]) bool) bool {
	if m == nil || m.Size.big == "" && m.Size.small < 64 {
		return is(m)
	}
	place := &asked[uint32(uintptr(unsafe.Pointer(m))>>4)*0x9E3779B1>>20]
	this := yes{weak.Make(m), reflect.ValueOf(is).Pointer()}
	if x := place.Load(); x != nil && *x == this {
		return true
	}
	if !is(m) {
		return false
	}
	place.Store(&this)
	return true
}

// Set is a set: a map's keys, in order.
type Set[T any] struct{ Tree *Map[T, bool] }

// Is reports whether x was made by the constructor T.
func Is[T any](x any) bool {
	_, ok := x.(T)
	return ok
}

// Same is x: it keeps the compiler from working out a constant that does not
// fit, where a value wraps.
func Same[T any](x T) T { return x }

// StrLt compares by code points, as Lean does.
func StrLt(a, b string) bool {
	for {
		if b == "" {
			return false
		}
		if a == "" {
			return true
		}
		x, n := utf8.DecodeRuneInString(a)
		y, m := utf8.DecodeRuneInString(b)
		if x != y {
			return x < y
		}
		a, b = a[n:], b[m:]
	}
}

// cells is a list of n elements to be filled in, next to each other in memory.
func cells[T any](n int) []List[T] {
	c := make([]List[T], n)
	for i := 1; i < n; i++ {
		c[i-1].Tail = &c[i]
	}
	return c
}

// Len is how many elements xs has.
func Len[T any](xs []T) Nat { return NatOf(uint64(len(xs))) }

// SetAt is xs with x at i.
func SetAt[T any](xs []T, i Nat, x T) []T {
	r := append([]T(nil), xs...)
	r[i.Int()] = x
	return r
}

// Push is xs, then x.
func Push[T any](xs []T, x T) []T {
	r := make([]T, len(xs)+1)
	copy(r, xs)
	r[len(xs)] = x
	return r
}

// OfList is a list as a slice.
func OfList[T any](l *List[T]) []T {
	n := 0
	for k := l; k != nil; k = k.Tail {
		n++
	}
	r := make([]T, 0, n)
	for ; l != nil; l = l.Tail {
		r = append(r, l.Head)
	}
	return r
}

// ToList is a slice as a list.
func ToList[T any](xs []T) *List[T] {
	if len(xs) == 0 {
		return nil
	}
	c := cells[T](len(xs))
	for i := range xs {
		c[i].Head = xs[i]
	}
	return &c[0]
}

// ListMap is a slice as a list, with each element mapped (boundary conversions).
func ListMap[A, B any](xs []A, f func(A) B) *List[B] {
	return ToList(MapSlice(xs, f))
}

// OfListMap is a list as a slice, with each element mapped (boundary conversions).
func OfListMap[A, B any](l *List[A], f func(A) B) []B {
	return MapSlice(OfList(l), f)
}

// MapSlice is a slice with each element mapped (boundary conversions).
func MapSlice[A, B any](xs []A, f func(A) B) []B {
	r := make([]B, len(xs))
	for i, x := range xs {
		r[i] = f(x)
	}
	return r
}

// Reverse is l backwards.
func Reverse[T any](l *List[T]) *List[T] { return ReverseOnto(l, nil) }

// ReverseOnto is l backwards, then rest.
func ReverseOnto[T any](l, rest *List[T]) *List[T] {
	n := 0
	for k := l; k != nil; k = k.Tail {
		n++
	}
	if n == 0 {
		return rest
	}
	c := cells[T](n)
	c[n-1].Tail = rest
	for i := n - 1; i >= 0; i-- {
		c[i].Head = l.Head
		l = l.Tail
	}
	return &c[0]
}

// Append is xs, then ys.
func Append[T any](xs, ys []T) []T {
	if len(ys) == 0 {
		return xs
	}
	return append(xs[:len(xs):len(xs)], ys...)
}

func clampIndex(n Nat, length int) int {
	if v, ok := n.Uint64(); ok && v < uint64(length) {
		return int(v)
	}
	return length
}

// Slice is xs from start up to stop, as far as it goes.
func Slice[T any](xs []T, start, stop Nat) []T {
	a, b := clampIndex(start, len(xs)), clampIndex(stop, len(xs))
	if a >= b {
		return nil
	}
	return xs[a:b:b]
}
