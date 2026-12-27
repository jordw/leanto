// Lean's Nat and Int. Leanto/Backend/Go/GoReal.lean proves what these functions
// return, as they are read from this file.

package rt

import (
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"slices"
	"strconv"
	"unsafe"
)

// Nat is Lean's Nat: an arbitrary-precision natural number. Values below 2^64
// are a plain uint64; larger ones keep their magnitude in a string holding
// the memory of its big.Word slice (see wordsString), so a Nat is immutable,
// never shares a mutable big.Int, and compares with == (each value has
// exactly one representation). The zero value is 0.
type Nat struct {
	small uint64
	big   string // the magnitude's words when the value is ≥ 2^64, else ""
}

// NatOf returns n as a Nat.
func NatOf(n uint64) Nat { return Nat{small: n} }

// A big Nat or Int keeps its magnitude as the memory of a []big.Word
// (little-endian words, the highest one not zero) viewed as a string, so
// that an operation reads its operands in place and keeps its result
// without copying either: math/big never writes to an operand, and nothing
// writes to a result's words once they are a string. Only strings made by
// wordsString may be viewed as words (they are word-aligned), and the
// words of one value are always the same bytes, so == compares values.
const wordBytes = bits.UintSize / 8

// wordsString is w's memory as a string, without copying. Nothing may
// write to w afterwards.
func wordsString(w []big.Word) string {
	return unsafe.String((*byte)(unsafe.Pointer(unsafe.SliceData(w))), len(w)*wordBytes)
}

// stringWords is the words of a string that wordsString made, without
// copying; they must not be written to.
func stringWords(s string) []big.Word {
	return unsafe.Slice((*big.Word)(unsafe.Pointer(unsafe.StringData(s))), len(s)/wordBytes)
}

// ownedWords is the magnitude of z as a string. z is a result nothing else
// holds, and must not be used afterwards. Its words are kept in place
// unless they would keep a much larger buffer alive (a small difference of
// two large numbers).
func ownedWords(z *big.Int) string {
	w := z.Bits()
	if cap(w) > 2*len(w)+8 {
		w = slices.Clone(w)
	}
	return wordsString(w)
}

// view sets z to n, without copying a big n, and returns z, which must not
// be written to.
func (n Nat) view(z *big.Int) *big.Int {
	if n.big == "" {
		return z.SetUint64(n.small)
	}
	return z.SetBits(stringWords(n.big))
}

// natOwned is z (not negative) as a Nat, keeping z's words: z is a result
// nothing else holds, and must not be used afterwards.
func natOwned(z *big.Int) Nat {
	if z.IsUint64() {
		return Nat{small: z.Uint64()}
	}
	return Nat{big: ownedWords(z)}
}

// NatFromString parses a decimal literal; it panics on anything else.
func NatFromString(s string) Nat {
	b, ok := new(big.Int).SetString(s, 10)
	if !ok || b.Sign() < 0 {
		panic(fmt.Sprintf("rt.NatFromString: %q", s))
	}
	return natOwned(b)
}

// Uint64 returns n and whether it fits in a uint64.
func (n Nat) Uint64() (uint64, bool) { return n.small, n.big == "" }

// Low64 is n modulo 2^64 (Lean's Nat.toUInt64, and the bits that UInt8 to
// UInt32 truncate further).
func (n Nat) Low64() uint64 {
	if n.big == "" {
		return n.small
	}
	w := stringWords(n.big) // at least 64 bits
	if bits.UintSize == 32 {
		return uint64(w[1])<<32 | uint64(w[0])
	}
	return uint64(w[0])
}

// Int returns n as an int index; Lean proved it in range, so it panics if not.
func (n Nat) Int() int {
	if n.big != "" || n.small > math.MaxInt {
		panic("rt: index out of range")
	}
	return int(n.small)
}

func (n Nat) String() string {
	if n.big == "" {
		return strconv.FormatUint(n.small, 10)
	}
	var x big.Int
	return n.view(&x).String()
}

// MarshalJSON writes n as a JSON number, all its digits (as math/big does).
func (n Nat) MarshalJSON() ([]byte, error) { return []byte(n.String()), nil }

// UnmarshalJSON reads a JSON number that is an integer and not negative, of
// any size. (null leaves n as it is, as encoding/json has it.)
func (n *Nat) UnmarshalJSON(text []byte) error {
	if string(text) == "null" {
		return nil
	}
	z, err := jsonInteger(text)
	if err != nil {
		return err
	}
	if z.Sign() < 0 {
		return fmt.Errorf("rt.Nat: %s is negative", text)
	}
	*n = natOwned(z)
	return nil
}

// jsonInteger is the integer that text is, in digits: 1.0 and 1e3 are not.
func jsonInteger(text []byte) (*big.Int, error) {
	z, ok := new(big.Int).SetString(string(text), 10)
	if !ok {
		return nil, fmt.Errorf("rt: expected an integer, got %s", text)
	}
	return z, nil
}

func (n Nat) IsZero() bool { return n == Nat{} }

func (n Nat) Add(m Nat) Nat {
	if n.big == "" && m.big == "" {
		if s, c := bits.Add64(n.small, m.small, 0); c == 0 {
			return Nat{small: s}
		}
	}
	var x, y, z big.Int
	return natOwned(z.Add(n.view(&x), m.view(&y)))
}

// Sub truncates at zero: 3 - 5 = 0.
func (n Nat) Sub(m Nat) Nat {
	if !m.Lt(n) {
		return Nat{}
	}
	if n.big == "" {
		return Nat{small: n.small - m.small}
	}
	var x, y, z big.Int
	return natOwned(z.Sub(n.view(&x), m.view(&y)))
}

func (n Nat) Mul(m Nat) Nat {
	if n.big == "" && m.big == "" {
		if hi, lo := bits.Mul64(n.small, m.small); hi == 0 {
			return Nat{small: lo}
		}
	}
	var x, y, z big.Int
	return natOwned(z.Mul(n.view(&x), m.view(&y)))
}

// Div is 0 when m is 0.
func (n Nat) Div(m Nat) Nat {
	if m.IsZero() {
		return Nat{}
	}
	if n.big == "" && m.big == "" {
		return Nat{small: n.small / m.small}
	}
	var x, y, z big.Int
	return natOwned(z.Quo(n.view(&x), m.view(&y)))
}

// Mod is n when m is 0.
func (n Nat) Mod(m Nat) Nat {
	if m.IsZero() {
		return n
	}
	if n.big == "" && m.big == "" {
		return Nat{small: n.small % m.small}
	}
	var x, y, z big.Int
	return natOwned(z.Rem(n.view(&x), m.view(&y)))
}

func (n Nat) Cmp(m Nat) int {
	if n.big == "" && m.big == "" {
		switch {
		case n.small < m.small:
			return -1
		case n.small > m.small:
			return 1
		}
		return 0
	}
	var x, y big.Int
	return n.view(&x).Cmp(m.view(&y))
}

func (n Nat) Lt(m Nat) bool { return n.Cmp(m) < 0 }

func (n Nat) Le(m Nat) bool { return n.Cmp(m) <= 0 }

// ToInt is Lean's Int.ofNat.
func (n Nat) ToInt() Int {
	if n.big != "" {
		return Int{small: 1, big: n.big} // the same magnitude, shared
	}
	if n.small <= math.MaxInt64 {
		return Int{small: int64(n.small)}
	}
	var z big.Int
	return Int{small: 1, big: ownedWords(z.SetUint64(n.small))}
}

// Int is Lean's Int: an arbitrary-precision integer, a plain int64 when it
// fits, else its sign in small (1 or -1) and its magnitude's words in big as
// for Nat (immutable, and comparable with ==). The zero value is 0.
type Int struct {
	small int64  // the value, or its sign (1 or -1) when big != ""
	big   string // the magnitude's words when outside int64, else ""
}

// IntOf returns n as an Int.
func IntOf(n int64) Int { return Int{small: n} }

// IntFromString parses a decimal literal; it panics on anything else.
func IntFromString(s string) Int {
	b, ok := new(big.Int).SetString(s, 10)
	if !ok {
		panic(fmt.Sprintf("rt.IntFromString: %q", s))
	}
	return intOwned(b)
}

// view sets z to a, without copying a big a, and returns z, which must not
// be written to.
func (a Int) view(z *big.Int) *big.Int {
	if a.big == "" {
		return z.SetInt64(a.small)
	}
	z.SetBits(stringWords(a.big))
	if a.small < 0 {
		z.Neg(z)
	}
	return z
}

// intOwned is z as an Int, keeping z's words: z is a result nothing else
// holds, and must not be used afterwards.
func intOwned(z *big.Int) Int {
	if z.IsInt64() {
		return Int{small: z.Int64()}
	}
	return Int{small: int64(z.Sign()), big: ownedWords(z)}
}

func (a Int) String() string {
	if a.big == "" {
		return strconv.FormatInt(a.small, 10)
	}
	var x big.Int
	return a.view(&x).String()
}

// MarshalJSON writes a as a JSON number, all its digits (as math/big does).
func (a Int) MarshalJSON() ([]byte, error) { return []byte(a.String()), nil }

// UnmarshalJSON reads a JSON number that is an integer, of any size. (null
// leaves a as it is, as encoding/json has it.)
func (a *Int) UnmarshalJSON(text []byte) error {
	if string(text) == "null" {
		return nil
	}
	z, err := jsonInteger(text)
	if err != nil {
		return err
	}
	*a = intOwned(z)
	return nil
}

func (a Int) Add(b Int) Int {
	if a.big == "" && b.big == "" {
		s := a.small + b.small
		if (s > a.small) == (b.small > 0) {
			return Int{small: s}
		}
	}
	var x, y, z big.Int
	return intOwned(z.Add(a.view(&x), b.view(&y)))
}

func (a Int) Sub(b Int) Int {
	if a.big == "" && b.big == "" {
		s := a.small - b.small
		if (s < a.small) == (b.small > 0) {
			return Int{small: s}
		}
	}
	var x, y, z big.Int
	return intOwned(z.Sub(a.view(&x), b.view(&y)))
}

func (a Int) Mul(b Int) Int {
	if a.big == "" && b.big == "" && a.small != math.MinInt64 && b.small != math.MinInt64 {
		hi, lo := bits.Mul64(absU(a.small), absU(b.small))
		if hi == 0 && lo <= math.MaxInt64 {
			if (a.small < 0) != (b.small < 0) {
				return Int{small: -int64(lo)}
			}
			return Int{small: int64(lo)}
		}
	}
	var x, y, z big.Int
	return intOwned(z.Mul(a.view(&x), b.view(&y)))
}

func (a Int) Neg() Int {
	if a.big == "" && a.small != math.MinInt64 {
		return Int{small: -a.small}
	}
	var x, z big.Int
	return intOwned(z.Neg(a.view(&x)))
}

// Div is Euclidean (Lean's Int.ediv: the remainder is never negative), and 0
// when b is 0. Go's / truncates instead.
func (a Int) Div(b Int) Int {
	if b == (Int{}) {
		return Int{}
	}
	if a.big == "" && b.big == "" && !(a.small == math.MinInt64 && b.small == -1) {
		q, r := a.small/b.small, a.small%b.small
		if r < 0 {
			if b.small > 0 {
				q--
			} else {
				q++
			}
		}
		return Int{small: q}
	}
	var x, y, z big.Int
	return intOwned(z.Div(a.view(&x), b.view(&y))) // big.Int.Div is Euclidean
}

// Mod is Euclidean (Lean's Int.emod: in [0, |b|)), and a when b is 0.
func (a Int) Mod(b Int) Int {
	if b == (Int{}) {
		return a
	}
	if a.big == "" && b.big == "" && b.small != -1 {
		r := a.small % b.small
		if r < 0 {
			if b.small > 0 {
				r += b.small
			} else {
				r -= b.small
			}
		}
		return Int{small: r}
	}
	var x, y, z big.Int
	return intOwned(z.Mod(a.view(&x), b.view(&y))) // big.Int.Mod is Euclidean
}

func (a Int) Cmp(b Int) int {
	if a.big == "" && b.big == "" {
		switch {
		case a.small < b.small:
			return -1
		case a.small > b.small:
			return 1
		}
		return 0
	}
	var x, y big.Int
	return a.view(&x).Cmp(b.view(&y))
}

func (a Int) Lt(b Int) bool { return a.Cmp(b) < 0 }

func (a Int) Le(b Int) bool { return a.Cmp(b) <= 0 }

// ToNat is Lean's Int.toNat: negative values become 0.
func (a Int) ToNat() Nat {
	if a.small < 0 { // a negative value, or the sign of one
		return Nat{}
	}
	return a.NatAbs()
}

// NatAbs is Lean's Int.natAbs.
func (a Int) NatAbs() Nat {
	if a.big == "" {
		return Nat{small: absU(a.small)}
	}
	var x big.Int
	if m := x.SetBits(stringWords(a.big)); m.IsUint64() {
		return Nat{small: m.Uint64()} // 2^63 ≤ |a| < 2^64
	}
	return Nat{big: a.big} // the same magnitude, shared
}

func absU(x int64) uint64 {
	if x < 0 {
		return uint64(-x)
	}
	return uint64(x)
}

// CharOfNat is Lean's Char.ofNat: 0 unless n is a Unicode scalar value (not
// a surrogate, at most U+10FFFF). A Char is a rune.
func CharOfNat(n Nat) rune {
	v, ok := n.Uint64()
	if !ok {
		return 0
	}
	if v < 0xD800 || (v > 0xDFFF && v <= 0x10FFFF) {
		return rune(v)
	}
	return 0
}
