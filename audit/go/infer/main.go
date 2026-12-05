// G1 without leanto: Go cannot infer A through Tree[A] when Tree is an
// interface whose method set does not mention A. `go run .` fails with
// "in call to f, cannot infer A"; f[A](x.L) compiles.
package main

type Tree[T any] interface{ isTree() }
type Leaf[T any] struct{}
type Node[T any] struct {
	L Tree[T]
	V T
}

func (Leaf[T]) isTree() {}
func (Node[T]) isTree() {}

func f[A any](x Tree[A]) int {
	switch x := x.(type) {
	case Node[A]:
		return 1 + f(x.L)
	}
	return 0
}

func main() { println(f[int](Node[int]{L: Leaf[int]{}})) }
