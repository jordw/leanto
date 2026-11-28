// Luhn and IBAN validation (Examples/Validators.lean; port of
// tests/ts/validators.test.ts), against tests/vectors/validators.json.
package tests

import (
	"testing"

	"leanto.gen/examples/validators"
)

func TestLuhnAndIbanReproduceEveryLeanVerdict(t *testing.T) {
	var v struct {
		Luhn []struct {
			Input      string `json:"input"`
			Valid      bool   `json:"valid"`
			CheckDigit string `json:"checkDigit"`
		} `json:"luhn"`
		Iban []struct {
			Input string `json:"input"`
			Valid bool   `json:"valid"`
		} `json:"iban"`
		Check []struct {
			Country     string `json:"country"`
			Bban        string `json:"bban"`
			CheckDigits string `json:"checkDigits"`
			Valid       bool   `json:"valid"`
		} `json:"ibanCheckDigits"`
	}
	readVectors(t, "validators.json", &v)
	if len(v.Luhn) != 110 || len(v.Iban) != 81 || len(v.Check) != 50 {
		t.Fatalf("%d, %d, %d cases", len(v.Luhn), len(v.Iban), len(v.Check))
	}
	for _, c := range v.Luhn {
		ok, d := validators.LuhnValid(c.Input), string(validators.LuhnCheckDigit(c.Input))
		if ok != c.Valid || d != c.CheckDigit {
			t.Errorf("luhn %q: got %v %q", c.Input, ok, d)
		}
	}
	for _, c := range v.Iban {
		if got := validators.IbanValid(c.Input); got != c.Valid {
			t.Errorf("iban %q: got %v", c.Input, got)
		}
	}
	for _, c := range v.Check {
		d := validators.IbanCheckDigits(c.Country, c.Bban)
		if ok := validators.IbanValid(c.Country + d + c.Bban); d != c.CheckDigits || ok != c.Valid {
			t.Errorf("check digits %s %s: got %q %v", c.Country, c.Bban, d, ok)
		}
	}
}
