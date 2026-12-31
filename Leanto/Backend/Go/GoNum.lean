/-!
# Representation types for Go's `rt.Nat` and `rt.Int`

Split out of `Leanto/Backend/Go/Go.lean` so `Leanto/Verification/JS.lean` does not
depend on Go's arithmetic proofs.
-/
namespace RuntimeGo

/-- rt.go:278 `Nat`. `small` is the value when `big` is `none` (Go's `big == ""`),
otherwise the zero value of the field, which `==` compares. -/
structure GoNat where
  small : Nat
  big : Option Nat

namespace GoNat

/-- The value a Go Nat denotes. -/
def val (n : GoNat) : Nat := n.big.getD n.small

/-- The representation invariant of rt.go:275-277 ("each value has exactly
one representation"): `big` is used exactly for values ≥ 2^64, with `small` 0,
and `small` holds the rest, a uint64. -/
def Ok (n : GoNat) : Prop :=
  match n.big with
  | none => n.small < 2 ^ 64
  | some m => 2 ^ 64 ≤ m ∧ n.small = 0

end GoNat

/-- rt.go:617 `Int`. `small` is the value when `big` is `none`; otherwise its
sign, and `big` holds the value itself (outside the int64 range). -/
structure GoInt where
  small : Int
  big : Option Int

namespace GoInt

/-- The value a Go Int denotes. -/
def val (a : GoInt) : Int := a.big.getD a.small

/-- The representation invariant (rt.go:614-616, "one representation per value"):
`big` is used exactly for values outside int64, with `small` their sign; `small`
holds the rest, an int64. -/
def Ok (a : GoInt) : Prop :=
  match a.big with
  | none => -2 ^ 63 ≤ a.small ∧ a.small < 2 ^ 63
  | some m => (m < -2 ^ 63 ∨ 2 ^ 63 ≤ m) ∧ a.small = if 0 < m then 1 else -1

end GoInt

end RuntimeGo
