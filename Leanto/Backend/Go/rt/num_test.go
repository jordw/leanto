package rt

import (
	"encoding/json"
	"math/big"
	"strings"
	"testing"
)

type numbers struct {
	N  Nat
	I  Int
	Ns []Nat
	P  *Nat
}

// A number is written as math/big writes it, and read back as itself, of any
// size: around 2^63 and 2^64 a Nat and an Int are held in another way.
func TestNumbersAsJSON(t *testing.T) {
	one := big.NewInt(1)
	for _, bits := range []uint{0, 1, 31, 32, 53, 62, 63, 64, 65, 127, 128, 200} {
		for d := int64(-2); d <= 2; d++ {
			for _, sign := range []int64{1, -1} {
				z := new(big.Int).Lsh(one, bits)
				z.Add(z, big.NewInt(d)).Mul(z, big.NewInt(sign))
				i := IntFromString(z.String())
				n := i.NatAbs()
				text, err := json.Marshal(numbers{n, i, []Nat{n, NatOf(0)}, &n})
				if err != nil {
					t.Fatal(err)
				}
				abs := new(big.Int).Abs(z)
				want, _ := json.Marshal(struct {
					N, I *big.Int
					Ns   []*big.Int
					P    *big.Int
				}{abs, z, []*big.Int{abs, new(big.Int)}, abs})
				if string(text) != string(want) {
					t.Fatalf("%s, not %s", text, want)
				}
				var back numbers
				if err := json.Unmarshal(text, &back); err != nil {
					t.Fatal(err)
				}
				if back.N != n || back.I != i || back.Ns[0] != n || *back.P != n {
					t.Fatalf("%s reads as %v", text, back)
				}
			}
		}
	}
}

// What is no number of the type is refused, not taken for another one.
func TestNumbersRefusedAsJSON(t *testing.T) {
	for _, c := range []struct{ text, says string }{
		{`{"N": -1}`, "negative"}, {`{"N": 1.5}`, "integer"}, {`{"N": 1e3}`, "integer"}, {`{"N": "1"}`, "integer"}, {`{"N": {}}`, "integer"},
		{`{"N": true}`, "integer"}, {`{"I": 0.0}`, "integer"}, {`{"I": "x"}`, "integer"}, {`{"Ns": [1, -2]}`, "negative"},
	} {
		var x numbers
		if err := json.Unmarshal([]byte(c.text), &x); err == nil || !strings.Contains(err.Error(), c.says) {
			t.Errorf("%s: %v", c.text, err)
		}
	}
	x := numbers{N: NatOf(3), I: IntOf(-3)}
	if err := json.Unmarshal([]byte(`{"N": null, "I": null}`), &x); err != nil || x.N != NatOf(3) || x.I != IntOf(-3) {
		t.Errorf("null: %v %v", x, err)
	}
}
