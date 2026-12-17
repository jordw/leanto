/-!
# Host model for the Go runtime: math/big (trusted)

H-big: the `math/big` operations the runtime calls on `*big.Int` values, each
stated as the mathematical operation its package documentation promises. A
`big.Int` is arbitrary precision, so each is exact, with no wrap. The runtime
keeps a value's magnitude as words (rt.go, `wordsString`/`stringWords`, the
unsafe round trip) and reads them back with `SetBits`; the model does not
model words, only the value they denote (H-words below).

* H-words (math/big `SetBits`/`Bits`, unsafe.String/unsafe.Slice): a magnitude
  viewed as words and read back with `SetBits` denotes the same value. The
  model's `big` field is that value.
-/

namespace HostGo

-- model: math/big `Int.Add`: z = x + y, exact.
def bigAdd (x y : Int) : Int := x + y

-- model: math/big `Int.Sub`: z = x - y, exact.
def bigSub (x y : Int) : Int := x - y

-- model: math/big `Int.Mul`: z = x * y, exact.
def bigMul (x y : Int) : Int := x * y

-- model: math/big `Int.Neg`: z = -x.
def bigNeg (x : Int) : Int := -x

-- model: math/big `Int.Exp(x, y, nil)`: z = x**y for y ≥ 0.
def bigExp (x : Int) (y : Nat) : Int := x ^ y

-- model: math/big `Int.Quo`: truncated division, "implements truncated division (like Go)".
def bigQuo (x y : Int) : Int := x.tdiv y

-- model: math/big `Int.Rem`: truncated remainder, the sign of x.
def bigRem (x y : Int) : Int := x.tmod y

-- model: math/big `Int.Div`: Euclidean division, "the remainder is never negative".
def bigDiv (x y : Int) : Int := x / y

-- model: math/big `Int.Mod`: Euclidean modulus, in [0, |y|).
def bigMod (x y : Int) : Int := x % y

-- model: math/big `Int.Lsh`: z = x << n, that is x * 2^n, exact.
def bigShl (x : Int) (n : Nat) : Int := x * 2 ^ n

-- model: math/big `Int.Rsh`: z = x >> n, that is floor(x / 2^n), as Go and the spec use for x ≥ 0.
def bigRsh (x : Int) (n : Nat) : Int := x / 2 ^ n

-- model: math/big `Int.BitLen`: the number of bits of |x|, 0 for 0 (so 2^BitLen > |x|). It returns an int, so the value is below 2^63 (H-size: Go's BitLen is an int).
def bigBitLen (x : Nat) : Nat := if x = 0 then 0 else Nat.log2 x + 1

-- model: math/big `Int.Cmp`: -1, 0 or +1 as x < y, x = y, x > y.
def bigCmp (x y : Int) : Int := if x < y then -1 else if x > y then 1 else 0

end HostGo
