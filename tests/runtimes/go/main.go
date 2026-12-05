// A host program using two separately generated modules (cart.gen:
// Examples.Cart, semver.gen: Examples.Semver; both `leanto gen --to go
// --runtime package`) and the one runtime module they require,
// github.com/jordw/leanto/runtime/go, installed from the repository's tag.
// It reads Lean's results (Cases.lean) on stdin and prints them recomputed.
package main

import (
	"bufio"
	"fmt"
	"os"
	"strings"

	"cart.gen/examples/cart"
	"github.com/jordw/leanto/runtime/go/rt"
	"semver.gen/examples/semver"
)

func main() {
	var items []cart.LineItem
	in := bufio.NewScanner(os.Stdin)
	in.Buffer(nil, 1<<20)
	for in.Scan() {
		f := strings.Split(in.Text(), "\t")
		switch f[0] {
		case "items":
			var err error
			if items, err = rt.ListCodec(cart.LineItemCodec()).Decode(f[1]); err != nil {
				panic(err)
			}
			fmt.Printf("items\t%s\n", rt.ListCodec(cart.LineItemCodec()).Encode(items))
		case "subtotal":
			fmt.Printf("subtotal\t%s\n", cart.Subtotal(items).String())
		case "version":
			fmt.Printf("version\t%s\t%s\n", f[1], semver.VersionToString(semver.VersionParse(f[1]).Value()))
		case "satisfies":
			fmt.Printf("satisfies\t%s\t%s\t%t\n", f[1], f[2], semver.Satisfies(f[1], semver.VersionParse(f[2]).Value()))
		default:
			panic("unknown line: " + in.Text())
		}
	}
}
