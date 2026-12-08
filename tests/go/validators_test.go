// Luhn and IBAN validation (Examples/Validators.lean; port of
// tests/ts/validators.test.ts), against tests/vectors/validators.json.
package tests

import (
	"fmt"
	"strconv"
	"testing"

	"leanto.gen/examples/validators"
	"leanto.gen/rt"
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

// Fixed-width integer fields (Examples/Validators.lean; §3.4 IntN): fits-
// checks (narrow-then-widen round trips), signed decimal parses that reject
// on overflow, a Float-to-Int32 wire count, and the 8-bit frame's
// length/checksum bytes, against tests/vectors/validators.json.
func optN[T any](o rt.Option[T]) *string {
	if v, ok := o.Get(); ok {
		s := fmt.Sprint(v)
		return &s
	}
	return nil
}

func TestFixedWidthFields(t *testing.T) {
	var v struct {
		Fits []struct {
			V       string `json:"v"`
			FitsI8  bool   `json:"fitsI8"`
			FitsI16 bool   `json:"fitsI16"`
			FitsI32 bool   `json:"fitsI32"`
		} `json:"fits"`
		Parses []struct {
			Input string  `json:"input"`
			I8    *string `json:"i8"`
			I16   *string `json:"i16"`
			I32   *string `json:"i32"`
			I64   *string `json:"i64"`
		} `json:"parses"`
		FloatToI32 []struct {
			X    string `json:"x"`
			Bits string `json:"bits"`
			I32  string `json:"i32"`
		} `json:"floatToI32"`
		Bytes []struct {
			Payload   string `json:"payload"`
			WireCount string `json:"wireCount"`
			Checksum  string `json:"checksum"`
		} `json:"bytes"`
		Frames []struct {
			Count    string `json:"count"`
			Payload  string `json:"payload"`
			Checksum string `json:"checksum"`
			Valid    bool   `json:"valid"`
		} `json:"frames"`
	}
	readVectors(t, "validators.json", &v)
	if len(v.Fits) != 18 || len(v.Parses) != 25 || len(v.FloatToI32) != 11 || len(v.Bytes) != 6 || len(v.Frames) != 6 {
		t.Fatalf("%d,%d,%d,%d,%d cases", len(v.Fits), len(v.Parses), len(v.FloatToI32), len(v.Bytes), len(v.Frames))
	}
	for _, c := range v.Fits {
		if ok := validators.FitsI8(i64(c.V)); ok != c.FitsI8 {
			t.Errorf("fitsI8 %s: got %v", c.V, ok)
		}
		if ok := validators.FitsI16(i64(c.V)); ok != c.FitsI16 {
			t.Errorf("fitsI16 %s: got %v", c.V, ok)
		}
		if ok := validators.FitsI32(i64(c.V)); ok != c.FitsI32 {
			t.Errorf("fitsI32 %s: got %v", c.V, ok)
		}
	}
	for _, c := range v.Parses {
		if !sameOpt(optN(validators.ParseI8(c.Input)), c.I8) || !sameOpt(optN(validators.ParseI16(c.Input)), c.I16) ||
			!sameOpt(optN(validators.ParseI32(c.Input)), c.I32) || !sameOpt(optN(validators.ParseInt64(c.Input)), c.I64) {
			t.Errorf("parse %q: got %s %s %s %s", c.Input, show(optN(validators.ParseI8(c.Input))),
				show(optN(validators.ParseI16(c.Input))), show(optN(validators.ParseI32(c.Input))), show(optN(validators.ParseInt64(c.Input))))
		}
	}
	for _, c := range v.FloatToI32 {
		b, err := strconv.ParseUint(c.Bits, 10, 64)
		if err != nil {
			t.Fatalf("bits %q: %v", c.Bits, err)
		}
		if got := fmt.Sprint(validators.FloatToI32(rt.FloatOfBits(b))); got != c.I32 {
			t.Errorf("floatToI32 %s: got %s", c.X, got)
		}
	}
	for _, c := range v.Bytes {
		if got := fmt.Sprint(validators.WireCount(c.Payload)); got != c.WireCount {
			t.Errorf("wireCount %q: got %s", c.Payload, got)
		}
		if got := fmt.Sprint(validators.ByteChecksum(c.Payload)); got != c.Checksum {
			t.Errorf("checksum %q: got %s", c.Payload, got)
		}
	}
	for _, c := range v.Frames {
		count, _ := strconv.ParseInt(c.Count, 10, 8)
		chk, _ := strconv.ParseInt(c.Checksum, 10, 8)
		if got := validators.FrameValid(int8(count), int8(chk), c.Payload); got != c.Valid {
			t.Errorf("frame %v: got %v", c, got)
		}
	}
}
