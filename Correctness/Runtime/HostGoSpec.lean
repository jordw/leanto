/-!
# Host model for the Go runtime: the Go language and math/bits (trusted)

Every definition here is an *H-clause*: an assumption about the host, not a
proof. Each is marked `-- model:` and cites the spec text it stands for.
`Correctness/Runtime/Go.lean` proves the runtime's functions equal to Lean's
primitives over these definitions and over `HostGoBig.lean`, and nothing else.

The H-clauses, for the audit:
* H-wrap  (Go spec, "Integer operators"): a signed N-bit result wraps into
  [-2^(N-1), 2^(N-1)); an unsigned one wraps modulo 2^N. `wrap64`, `wrapS`, `wrapU`.
* H-quo, H-rem (Go spec, "Arithmetic operators"): `/` truncates toward zero and
  `%` has the sign of the dividend. `goQuo`, `goRem`.
* H-bits (math/bits, `Add64`, `Mul64`). `bitsAdd64`, `bitsMul64`.
* H-big (math/big, in `HostGoBig.lean`).

The runtime guards divisor zero itself (rt.go), so these clauses are only
used with a nonzero divisor where Go would panic.
-/

namespace HostGo

-- model: Go spec "Integer operators": an int64 result wraps to two's complement, i.e. into [-2^63, 2^63).
def wrap64 (x : Int) : Int := ((x + 2 ^ 63) % 2 ^ 64) - 2 ^ 63

-- model: Go spec "Integer operators": an N-bit signed result wraps to two's complement; `Int.bmod` is that representative (Int.bmod_def).
def wrapS (w : Nat) (x : Int) : Int := x.bmod (2 ^ w)

-- model: Go spec "Integer operators": an N-bit unsigned result wraps modulo 2^N.
def wrapU (w : Nat) (x : Int) : Int := x % ((2 ^ w : Nat) : Int)

-- model: Go spec "Arithmetic operators": `x / y` truncates toward zero (`Int.tdiv`).
def goQuo (x y : Int) : Int := x.tdiv y

-- model: Go spec "Arithmetic operators": `x % y` has the sign of `x`, and `x == x/y*y + x%y` (`Int.tmod`).
def goRem (x y : Int) : Int := x.tmod y

-- model: math/bits `Add64(x, y, carry)` returns the sum mod 2^64 and the carry out, (x+y+carry) >> 64.
def bitsAdd64 (x y c : Nat) : Nat × Nat := ((x + y + c) % 2 ^ 64, (x + y + c) / 2 ^ 64)

-- model: math/bits `Mul64(x, y)` returns the high and low 64-bit words of the product: (x*y) >> 64, (x*y) mod 2^64.
def bitsMul64 (x y : Nat) : Nat × Nat := ((x * y) / 2 ^ 64, (x * y) % 2 ^ 64)

end HostGo
