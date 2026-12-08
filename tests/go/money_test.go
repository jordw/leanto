// Money formatting and parsing (Examples/Money.lean; port of
// tests/ts/money.test.ts), against tests/vectors/money.json.
package tests

import (
	"fmt"
	"strconv"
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

func i64(s string) int64   { n, _ := strconv.ParseInt(s, 10, 64); return n }
func fbits(t *testing.T, s string) float64 {
	t.Helper()
	b, err := strconv.ParseUint(s, 10, 64)
	if err != nil {
		t.Fatalf("bits %q: %v", s, err)
	}
	return rt.FloatOfBits(b)
}

// Float and Int64 money ops (Examples/Money.lean; §3.4): round to a cent,
// convert at a Float rate, apply a percentage, truncating splits, and the
// wrapping ledger, against tests/vectors/money.json.
func TestFloatInt64MoneyOps(t *testing.T) {
	var v struct {
		Round []struct {
			X     string `json:"x"`
			Bits  string `json:"bits"`
			Round string `json:"round"`
		} `json:"round"`
		Convert []struct {
			Amount   string `json:"amount"`
			Rate     string `json:"rate"`
			RateBits string `json:"rateBits"`
			Convert  string `json:"convert"`
		} `json:"convert"`
		Percent []struct {
			Amount  string `json:"amount"`
			Pct     string `json:"pct"`
			PctBits string `json:"pctBits"`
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
	if len(v.Round) != 17 || len(v.Convert) != 12 || len(v.Percent) != 10 ||
		len(v.Split) != 10 || len(v.Add) != 6 || len(v.Ledger) != 4 {
		t.Fatalf("%d,%d,%d,%d,%d,%d cases", len(v.Round), len(v.Convert), len(v.Percent), len(v.Split), len(v.Add), len(v.Ledger))
	}
	for _, c := range v.Round {
		if got := fmt.Sprint(money.RoundCents(fbits(t, c.Bits))); got != c.Round {
			t.Errorf("round %s: got %s", c.X, got)
		}
	}
	for _, c := range v.Convert {
		if got := fmt.Sprint(money.ConvertCents(i64(c.Amount), fbits(t, c.RateBits))); got != c.Convert {
			t.Errorf("convert %s@%s: got %s", c.Amount, c.Rate, got)
		}
	}
	for _, c := range v.Percent {
		if got := fmt.Sprint(money.PercentOf(i64(c.Amount), fbits(t, c.PctBits))); got != c.Percent {
			t.Errorf("percent %s@%s: got %s", c.Amount, c.Pct, got)
		}
	}
	for _, c := range v.Split {
		if got := fmt.Sprint(money.SplitCharge(i64(c.Amount), i64(c.N))); got != c.Split {
			t.Errorf("split %s/%s: got %s", c.Amount, c.N, got)
		}
		if got := fmt.Sprint(money.ChargeRemainder(i64(c.Amount), i64(c.N))); got != c.Remainder {
			t.Errorf("remainder %s%%%s: got %s", c.Amount, c.N, got)
		}
	}
	for _, c := range v.Add {
		if got := fmt.Sprint(money.CentsAdd(i64(c.A), i64(c.B))); got != c.Sum {
			t.Errorf("add %s+%s: got %s", c.A, c.B, got)
		}
	}
	for _, c := range v.Ledger {
		cs := make([]int64, len(c.Charges))
		for i, s := range c.Charges {
			cs[i] = i64(s)
		}
		if got := fmt.Sprint(money.LedgerBalance(cs)); got != c.Balance {
			t.Errorf("ledger %v: got %s", c.Charges, got)
		}
	}
}
