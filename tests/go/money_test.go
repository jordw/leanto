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

// Whole-number money ops (Examples/Money.lean): convert at a rate, apply a
// percentage, split, add and sum a ledger, against tests/vectors/money.json.
func TestMoneyOps(t *testing.T) {
	var v struct {
		Convert []struct {
			A       string `json:"a"`
			B       string `json:"b"`
			Convert string `json:"convert"`
		} `json:"convert"`
		Percent []struct {
			A       string `json:"a"`
			B       string `json:"b"`
			Percent string `json:"percent"`
		} `json:"percent"`
		Split []struct {
			Amount    string `json:"amount"`
			N         string `json:"n"`
			Split     string `json:"split"`
			Remainder string `json:"remainder"`
		} `json:"split"`
		Add []struct {
			A   string `json:"a"`
			B   string `json:"b"`
			Sum string `json:"sum"`
		} `json:"add"`
		Ledger []struct {
			Charges []string `json:"charges"`
			Balance string   `json:"balance"`
		} `json:"ledger"`
	}
	readVectors(t, "money.json", &v)
	if len(v.Convert) != 240 || len(v.Percent) != 240 || len(v.Split) != 140 || len(v.Add) != 60 || len(v.Ledger) != 4 {
		t.Fatalf("%d,%d,%d,%d,%d cases", len(v.Convert), len(v.Percent), len(v.Split), len(v.Add), len(v.Ledger))
	}
	for _, c := range v.Convert {
		if got := money.ConvertCents(rt.IntFromString(c.A), rt.IntFromString(c.B)).String(); got != c.Convert {
			t.Errorf("convert %s@%s: got %s", c.A, c.B, got)
		}
	}
	for _, c := range v.Percent {
		if got := money.PercentOf(rt.IntFromString(c.A), rt.IntFromString(c.B)).String(); got != c.Percent {
			t.Errorf("percent %s@%s: got %s", c.A, c.B, got)
		}
	}
	for _, c := range v.Split {
		if got := money.SplitCharge(rt.IntFromString(c.Amount), rt.IntFromString(c.N)).String(); got != c.Split {
			t.Errorf("split %s/%s: got %s", c.Amount, c.N, got)
		}
		if got := money.ChargeRemainder(rt.IntFromString(c.Amount), rt.IntFromString(c.N)).String(); got != c.Remainder {
			t.Errorf("remainder %s%%%s: got %s", c.Amount, c.N, got)
		}
	}
	for _, c := range v.Add {
		if got := money.CentsAdd(rt.IntFromString(c.A), rt.IntFromString(c.B)).String(); got != c.Sum {
			t.Errorf("add %s+%s: got %s", c.A, c.B, got)
		}
	}
	for _, c := range v.Ledger {
		cs := make([]rt.Int, len(c.Charges))
		for i, s := range c.Charges {
			cs[i] = rt.IntFromString(s)
		}
		if got := money.LedgerBalance(cs).String(); got != c.Balance {
			t.Errorf("ledger %v: got %s", c.Charges, got)
		}
	}
}
