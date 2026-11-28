// Money formatting and parsing (Examples/Money.lean; port of
// tests/ts/money.test.ts), against tests/vectors/money.json.
package tests

import (
	"testing"

	"leanto.gen/examples/money"
	"leanto.gen/rt"
)

func optInt(o rt.Option[rt.Int]) *string {
	if v, ok := o.Get(); ok {
		s := v.String()
		return &s
	}
	return nil
}

func sameOpt(a, b *string) bool { return (a == nil && b == nil) || (a != nil && b != nil && *a == *b) }

func show(s *string) string {
	if s == nil {
		return "none"
	}
	return *s
}

func TestMoneyFormatAndParseReproduceEveryLeanAmount(t *testing.T) {
	var v struct {
		Format []struct {
			Cents      string  `json:"cents"`
			Format     string  `json:"format"`
			Parse      *string `json:"parse"`
			Plain      string  `json:"plain"`
			ParsePlain *string `json:"parsePlain"`
		} `json:"format"`
		Parse []struct {
			Input string  `json:"input"`
			Parse *string `json:"parse"`
		} `json:"parse"`
	}
	readVectors(t, "money.json", &v)
	if len(v.Format) != 346 || len(v.Parse) != 63 {
		t.Fatalf("%d, %d cases", len(v.Format), len(v.Parse))
	}
	for _, c := range v.Format {
		s := money.Format(rt.IntFromString(c.Cents))
		p, pp := optInt(money.Parse(s)), optInt(money.Parse(c.Plain))
		if s != c.Format || !sameOpt(p, c.Parse) || !sameOpt(pp, c.ParsePlain) {
			t.Errorf("%s: got %q %s %s", c.Cents, s, show(p), show(pp))
		}
	}
	for _, c := range v.Parse {
		if p := optInt(money.Parse(c.Input)); !sameOpt(p, c.Parse) {
			t.Errorf("%q: got %s, want %s", c.Input, show(p), show(c.Parse))
		}
	}
}
