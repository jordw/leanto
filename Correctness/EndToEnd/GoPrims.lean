import Correctness.Runtime.GoStd
import Correctness.EndToEnd.RustPrims
import Correctness.Target.TS.IRInv
import Leanto.EndToEnd.GoPrims

/-!
# Go primitives: the runtime function returns what `evalPrim` returns (link 4)

The Go semantics (Correctness/Target/Go/Sem.lean) evaluates a primitive as the
IR evaluator does, `evalPrim`; the generated Go calls the runtime's method or
the host's operator for it (`Leanto/Backend/Go.lean`, `prim`, `numOp`, `eqOp`).
`GoLink op` states, for one primitive, that the two agree: whenever `evalPrim`
returns a value `v` on the values the runtime's arguments denote, the runtime
function, as Correctness/Runtime/Go.lean transcribes it from
`runtime/go/rt/rt.go` (over the representations `GoNat` and `GoInt` with their
invariants `Ok`, and Lean's `List` for a Go slice), returns a value that
denotes `v`.

Each entry of `goLinkedPrims` (Leanto/EndToEnd/GoPrims.lean) is proved here
(`goLink_of_linked`, by cases on the table); any other primitive has no link
(`GoLink op = False`), and a function that evaluates one is not proved end to
end.

What each spelling of the generated Go calls:
* `a.Add(b)` … `a.Mod(b)` on `rt.Nat`/`rt.Int` are the runtime's methods,
  proved in Correctness/Runtime/Go.lean (`natAdd_correct` …);
* `a.Lt(b)`, `a.Le(b)` are `a.Cmp(b) < 0`, `a.Cmp(b) <= 0` (quoted below);
* `a == b` on `rt.Nat`/`rt.Int` is Go's struct equality (`-- model:` below),
  which is equality of the values because the representation is canonical
  (`GoNat.Ok`, `GoInt.Ok`: `goNatEq_spec`, `goIntEq_spec`); `a.IsZero()`, the
  spelling of a comparison with the literal `0`, is `natIsZero` (`natEq_zero`);
  `a != b` is `!(a == b)`;
* `nil`, `[]T{}`, `[]T{a, b}` and `rt.Cons(x, xs)` on slices (`-- model:`
  below, `goCons`);
* `!`, `&&`, `||` on `bool` are the host's operators (`-- model:` below).
-/

namespace Correctness.EndToEnd.Go

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval
open RuntimeGo HostGo
open Correctness.EndToEnd.UInt (wOk wOk_cases uops_spec uintOfNat_eq litU arms_uint1 arms_uint2)
open Lean (Name)

deriving instance DecidableEq for GoNat
deriving instance DecidableEq for GoInt

/- source: runtime/go/rt/rt.go
func (n Nat) Lt(m Nat) bool { return n.Cmp(m) < 0 }
func (n Nat) Le(m Nat) bool { return n.Cmp(m) <= 0 }
-/
def natLt (n m : GoNat) : Bool := decide (natCmp n m < 0)
def natLe (n m : GoNat) : Bool := decide (natCmp n m ≤ 0)

/- source: runtime/go/rt/rt.go
func (a Int) Lt(b Int) bool { return a.Cmp(b) < 0 }
func (a Int) Le(b Int) bool { return a.Cmp(b) <= 0 }
-/
def intLt (a b : GoInt) : Bool := decide (intCmp a b < 0)
def intLe (a b : GoInt) : Bool := decide (intCmp a b ≤ 0)

-- model: Go `==` on structs (The Go Programming Language Specification, "Comparison
-- operators": struct values are equal if their corresponding non-blank fields are equal;
-- strings compare bytewise); `big` holds a value's normalised words, one string per value (rt.go:275).
def goNatEq (n m : GoNat) : Bool := decide (n = m)

-- model: Go `==` on structs, as for `goNatEq` (the Go specification, "Comparison operators");
-- `Int`'s fields are `small int64` and `big string` (rt.go:571).
def goIntEq (a b : GoInt) : Bool := decide (a = b)

/- source: runtime/go/rt/rt.go
func Cons[T any](x T, xs []T) []T {
	out := make([]T, 0, len(xs)+1)
	return append(append(out, x), xs...)
}
-/
-- model: Go's `make([]T, 0, k)` is an empty slice and `append(s, x...)` the slice of `s`'s
-- elements then `x`'s (the Go specification, "Making slices, maps and channels" and
-- "Appending to and copying slices"): `Cons` is the slice `x` then `xs`.
def goCons {α : Type} (x : α) (xs : List α) : List α := ([] ++ [x]) ++ xs

-- model: a Go slice literal `[]T{a, b, …}` lists its elements in order, and `nil` and
-- `[]T{}` are the slice of no elements (the Go specification, "Composite literals",
-- "Slice types": a nil slice has length 0).
def goSliceLit {α : Type} (xs : List α) : List α := xs

-- model: Go's `!`, `&&` and `||` on `bool` (the Go specification, "Logical operators"):
-- negation, conditional AND, conditional OR.
def goNot (a : Bool) : Bool := !a
def goAnd (a b : Bool) : Bool := a && b
def goOr (a b : Bool) : Bool := a || b


/-! ## Options, pairs, slices and strings: the runtime's types and the host's operators -/

/- source: runtime/go/rt/rt.go
func (o Option[T]) IsSome() bool   { return o.some }
func (o Option[T]) IsNone() bool   { return !o.some }
-/
def goIsSome {α : Type} (o : GoOption α) : Bool := o.some
def goIsNone {α : Type} (o : GoOption α) : Bool := !o.some

/- source: runtime/go/rt/rt.go
func (o Option[T]) GetD(d T) T {
	if o.some {
		return o.value
	}
	return d
}
-/
def goGetD {α : Type} (o : GoOption α) (d : α) : α := if o.some then o.value else d

-- model: `p.Fst` and `p.Snd` are the fields of the struct `p` (the Go specification, "Selectors").
def goFst {α β : Type} (p : GoPair α β) : α := p.fst
def goSnd {α β : Type} (p : GoPair α β) : β := p.snd

/- source: runtime/go/rt/rt.go
func Len[T any](xs []T) Nat { return NatOf(uint64(len(xs))) }
-/
-- model: `len(xs)` is the slice's number of elements, a non-negative `int` (the Go specification,
-- "Length and capacity"), so `uint64` of it is the same number; `NatOf` is `Nat{small: n}` (rt.go:234),
-- the canonical Nat of a number below 2^64 (`natOf`). A slice's length is below 2^63 (an `int`).
def goLen {α : Type} (xs : List α) : GoNat := natOf xs.length

-- model: `len(xs) == 0` (the Go specification, "Length and capacity", "Comparison operators").
def goLenIsZero {α : Type} (xs : List α) : Bool := decide (xs.length = 0)

-- model: `slices.Concat(xs, ys)` returns a new slice of `xs`'s elements then `ys`'s
-- (Go standard library, package slices, `func Concat[S ~[]E, E any](slices ...S) S`).
def goConcat {α : Type} (xs ys : List α) : List α := xs ++ ys

-- model: a Go string holds the UTF-8 encoding of the Lean string it represents; `a + b` is the
-- concatenation of the encodings (the Go specification, "String concatenation"), which encodes
-- the concatenated string, and `a == b` compares the encodings bytewise ("Comparison
-- operators"), equal exactly when the strings are (UTF-8 is injective).
def goStrCat (a b : String) : String := a ++ b
def goStrEq (a b : String) : Bool := decide (a = b)

-- model: `string(r)` for a rune `r` holding a code point (the Go specification, "Conversions to
-- and from a string type"): the string of the UTF-8 encoding of that code point, i.e. of the
-- Lean character. `a + string(c)` is then `a` followed by it ("String concatenation").
def goStrOfRune (c : Char) : String := String.singleton c
def goStrPush (a : String) (c : Char) : String := goStrCat a (goStrOfRune c)

-- model: a Go `rune` (an `int32`) holds the code point of the Lean `Char` it denotes, and `==`,
-- `<`, `<=` on runes compare those integers (the Go specification, "Numeric types", "Comparison
-- operators").
def goRuneEq (c d : Char) : Bool := decide (c.toNat = d.toNat)
def goRuneLt (c d : Char) : Bool := decide (c.toNat < d.toNat)
def goRuneLe (c d : Char) : Bool := decide (c.toNat ≤ d.toNat)

-- model: `uint64(r)` of a rune holding a code point (non-negative, below 2^32) is that number
-- (the Go specification, "Conversions between numeric types"), and `NatOf` is `Nat{small: n}`
-- (`natOf`, the canonical Nat of a number below 2^64).
def goCharToNat (c : Char) : GoNat := natOf c.toNat

/- source: runtime/go/rt/rt.go
func (n Nat) Max(m Nat) Nat {
	if n.Le(m) {
		return m
	}
	return n
}
-/
def natMax (n m : GoNat) : GoNat := if natLe n m then m else n

/- source: runtime/go/rt/rt.go
func (n Nat) Min(m Nat) Nat {
	if n.Le(m) {
		return n
	}
	return m
}
-/
def natMin (n m : GoNat) : GoNat := if natLe n m then n else m

/-! ## Canonical representations: `==` is equality of the values -/

theorem goNat_ext {n m : GoNat} (hn : n.Ok) (hm : m.Ok) (h : n.val = m.val) : n = m := by
  obtain ⟨ns, nb⟩ := n
  obtain ⟨ms, mb⟩ := m
  unfold GoNat.Ok at hn hm
  unfold GoNat.val at h
  cases nb with
  | none => cases mb with
    | none => simp_all
    | some y => simp at hn hm h; omega
  | some x => cases mb with
    | none => simp at hn hm h; omega
    | some y => simp at hn hm h; simp [h, hn.2, hm.2]

theorem goNatEq_spec {n m : GoNat} (hn : n.Ok) (hm : m.Ok) : goNatEq n m = decide (n.val = m.val) := by
  unfold goNatEq
  by_cases h : n.val = m.val
  · simp [goNat_ext hn hm h]
  · have : n ≠ m := fun e => h (by rw [e])
    simp [h, this]

theorem goInt_ext {a b : GoInt} (ha : a.Ok) (hb : b.Ok) (h : a.val = b.val) : a = b := by
  obtain ⟨as_, ab⟩ := a
  obtain ⟨bs, bb⟩ := b
  unfold GoInt.Ok at ha hb
  unfold GoInt.val at h
  cases ab with
  | none => cases bb with
    | none => simp_all
    | some y => simp at ha hb h; omega
  | some x => cases bb with
    | none => simp at ha hb h; omega
    | some y => simp at ha hb h; simp [h, ha.2, hb.2]

theorem goIntEq_spec {a b : GoInt} (ha : a.Ok) (hb : b.Ok) : goIntEq a b = decide (a.val = b.val) := by
  unfold goIntEq
  by_cases h : a.val = b.val
  · simp [goInt_ext ha hb h]
  · have : a ≠ b := fun e => h (by rw [e])
    simp [h, this]

theorem natLt_spec (n m : GoNat) : natLt n m = decide (n.val < m.val) := by
  unfold natLt; rw [natCmp_correct]
  by_cases h : n.val < m.val <;> simp [h]
  split <;> omega

theorem natLe_spec (n m : GoNat) : natLe n m = decide (n.val ≤ m.val) := by
  unfold natLe; rw [natCmp_correct]
  by_cases h : n.val < m.val
  · simp [h, Nat.le_of_lt h]
  · by_cases h' : n.val > m.val
    · simp [h, h']
    · simp [h, h']; omega

theorem intLt_spec (a b : GoInt) : intLt a b = decide (a.val < b.val) := by
  unfold intLt; rw [intCmp_correct]
  by_cases h : a.val < b.val <;> simp [h]
  split <;> omega

theorem intLe_spec (a b : GoInt) : intLe a b = decide (a.val ≤ b.val) := by
  unfold intLe; rw [intCmp_correct]
  by_cases h : a.val < b.val
  · simp [h, Int.le_of_lt h]
  · by_cases h' : a.val > b.val
    · simp [h, h']
    · simp [h, h']; omega

/-- `x.IsZero()`, the spelling of `x == 0`. -/
theorem natEq_zero {n : GoNat} (hn : n.Ok) : natIsZero n = decide (n.val = 0) := by
  by_cases h : n.val = 0
  · simp [h, (natIsZero_iff hn).mpr h]
  · have : natIsZero n ≠ true := fun e => h ((natIsZero_iff hn).mp e)
    simp [h] at this ⊢; exact this

-- model: `+`, `-`, `*` on `uintN` values (the Go specification, "Arithmetic operators": for
-- unsigned integers `+`, `-`, `*` are computed modulo 2^N, "Integer overflow"); `==`, `<`, `<=`
-- compare the numbers ("Comparison operators").
def goUAdd (w a b : Nat) : Nat := (a + b) % 2 ^ w
def goUSub (w a b : Nat) : Nat := (a + 2 ^ w - b) % 2 ^ w
def goUMul (w a b : Nat) : Nat := (a * b) % 2 ^ w
def goUEq (a b : Nat) : Bool := decide (a = b)
def goULt (a b : Nat) : Bool := decide (a < b)
def goULe (a b : Nat) : Bool := decide (a ≤ b)

-- model: `rt.UDiv(a, b)` and `rt.UMod(a, b)` return what `uDiv`, `uMod` (RuntimeGo, Go.lean) return,
-- as numbers (an in-range quotient or remainder is not negative).
def goUDiv (a b : Nat) : Nat := (uDiv a b).toNat
def goUMod (a b : Nat) : Nat := (uMod a b).toNat

-- model: `&`, `|`, `^` on `uintN` are bitwise on the numbers, `x << c` and `x >> c` shift by `c`
-- (a left shift discards the bits beyond the width), and the generated code reduces the count
-- `c` modulo the width, as Lean's `UIntN` shifts do; `^x` is the bitwise complement within the
-- width (the Go specification, "Arithmetic operators": "&", "|", "^", "<<", ">>", and for `^x`
-- "m ^ x with m = "all bits set to 1" for unsigned x").
def goUAnd (a b : Nat) : Nat := a &&& b
def goUOr (a b : Nat) : Nat := a ||| b
def goUXor (a b : Nat) : Nat := a ^^^ b
def goUShl (w a b : Nat) : Nat := (a <<< (b % w)) % 2 ^ w
def goUShr (w a b : Nat) : Nat := a >>> (b % w)
def goUNot (w a : Nat) : Nat := 2 ^ w - 1 - a

-- model: `NatOf(uint64(x))` of a `uintN` value `x` is the canonical Nat of the number `x`
-- (below 2^64: Go specification, "Conversions between numeric types").
def goUToNat (x : Nat) : GoNat := natOf x

-- model: `uintN(n.Low64())` (the Go specification, "Conversions between numeric types": a
-- conversion of an unsigned integer to a narrower type truncates, keeping the low N bits).
def goUOfNat (w : Nat) (n : GoNat) : Nat := natLow64 n % 2 ^ w

-- model: `+`, `-`, `*` on `int64` values wrap in two's complement (the Go specification, "Arithmetic
-- operators": "For signed integers, the operations +, -, *, /, and << may legally overflow and the
-- resulting value exists and is deterministically defined by the signed integer representation, the
-- operation, and its operands"); `==`, `<`, `<=` compare the numbers ("Comparison operators").
def goSAdd (a b : Int) : Int := wrap64 (a + b)
def goSSub (a b : Int) : Int := wrap64 (a - b)
def goSMul (a b : Int) : Int := wrap64 (a * b)
def goSEq (a b : Int) : Bool := decide (a = b)
def goSLt (a b : Int) : Bool := decide (a < b)
def goSLe (a b : Int) : Bool := decide (a ≤ b)

/-- An `int64` value: in the range of Go's `int64`. -/
def SOk (a : Int) : Prop := -2 ^ 63 ≤ a ∧ a < 2 ^ 63

/-- A binary `sint64` primitive is the host's `f` (on operands in range). -/
def SBin (op : String) (f : Int → Int → Int) : Prop :=
  ∀ (a b : Int), SOk a → SOk b → ∀ (ap : Val → List Val → EvalM Val)
    (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.sint 64 op) [.sint 64 a, .sint 64 b]) p s = .ok (v, s') → v = .sint 64 (f a b)

/-- A `sint64` comparison is the host's `f`. -/
def SRel (op : String) (f : Int → Int → Bool) : Prop :=
  ∀ (a b : Int), SOk a → SOk b → ∀ (ap : Val → List Val → EvalM Val)
    (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.sint 64 op) [.sint 64 a, .sint 64 b]) p s = .ok (v, s') → v = .bool (f a b)


/-! ### Floats (rt.go:2323-2372): `float64` is IEEE 754 binary64, as Lean's `Float` -/

-- model: a Go `float64` value is a Lean `Float`: both are IEEE 754-2019 binary64 (the Go
-- specification, "Numeric types": "float64 the set of all IEEE 754 64-bit floating-point numbers").
-- model: `a + b`, `a - b`, `a * b`, `a / b` and `-x` on `float64` are the IEEE 754 operations, round
-- to nearest even (the Go specification, "Arithmetic operators"), the operations Lean's `Float`
-- instances compute (C's double arithmetic); `==`, `<`, `<=` are the IEEE comparisons (the Go
-- specification, "Comparison operators": a NaN is unequal and unordered), as `Float.beq`, `<`, `≤`.
-- model: `math.Abs`, `math.Sqrt`, `math.Floor`, `math.Ceil` are the exact IEEE operations (package
-- math: "Abs returns the absolute value of x", "Sqrt returns the square root of x", "Floor
-- returns the greatest integer value less than or equal to x", "Ceil ..."), as Lean's `Float.abs`,
-- `Float.sqrt`, `Float.floor`, `Float.ceil`.
-- model: `math.IsNaN(x)` and `math.IsInf(x, 0)` report a NaN and an infinity of either sign (package
-- math), as `Float.isNaN`, `Float.isInf`; `math.Float64frombits(b)` reinterprets the 64 bits `b`
-- (package math), as `Float.ofBits`.
def goCanonNaN : Float := Float.ofBits 0x7ff8000000000000

/- source: runtime/go/rt/rt.go
func floatCanon(r float64) float64 {
	if math.IsNaN(r) {
		return math.Float64frombits(0x7ff8000000000000)
	}
	return r
}
-/
def goFloatCanon (r : Float) : Float := if r.isNaN then goCanonNaN else r

/- source: runtime/go/rt/rt.go
func FloatAdd(a, b float64) float64 { return floatCanon(a + b) }
-/
def goFloatAdd (a b : Float) : Float := goFloatCanon (a + b)
/- source: runtime/go/rt/rt.go
func FloatSub(a, b float64) float64 { return floatCanon(a - b) }
-/
def goFloatSub (a b : Float) : Float := goFloatCanon (a - b)
/- source: runtime/go/rt/rt.go
func FloatMul(a, b float64) float64 { return floatCanon(a * b) }
-/
def goFloatMul (a b : Float) : Float := goFloatCanon (a * b)
/- source: runtime/go/rt/rt.go
func FloatDiv(a, b float64) float64 { return floatCanon(a / b) }
-/
def goFloatDiv (a b : Float) : Float := goFloatCanon (a / b)
/- source: runtime/go/rt/rt.go
func FloatAbs(x float64) float64  { return floatCanon(math.Abs(x)) }
-/
def goFloatAbs (x : Float) : Float := goFloatCanon (Float.abs x)
/- source: runtime/go/rt/rt.go
func FloatSqrt(x float64) float64 { return floatCanon(math.Sqrt(x)) }
-/
def goFloatSqrt (x : Float) : Float := goFloatCanon (Float.sqrt x)
/- source: runtime/go/rt/rt.go
func FloatNeg(x float64) float64 {
	if math.IsNaN(x) {
		return math.Float64frombits(0x7ff8000000000000)
	}
	return -x
}
-/
def goFloatNeg (x : Float) : Float := if x.isNaN then goCanonNaN else Float.neg x

/- source: runtime/go/rt/rt.go
func FloatFloor(x float64) float64 { return floatCanon(math.Floor(x)) }
-/
def goFloatFloor (x : Float) : Float := goFloatCanon (Float.floor x)
/- source: runtime/go/rt/rt.go
func FloatCeil(x float64) float64  { return floatCanon(math.Ceil(x)) }
-/
def goFloatCeil (x : Float) : Float := goFloatCanon (Float.ceil x)
/- source: runtime/go/rt/rt.go
func FloatIsNan(x float64) bool { return math.IsNaN(x) }
-/
def goFloatIsNaN (x : Float) : Bool := x.isNaN
/- source: runtime/go/rt/rt.go
func FloatIsInf(x float64) bool    { return math.IsInf(x, 0) }
-/
def goFloatIsInf (x : Float) : Bool := x.isInf

-- model: `math.Float64bits(x)` is the IEEE 754 binary64 bit pattern of `x` (package math), as
-- `Float.toBits`; `float64(n)` of an integer is the IEEE round-to-nearest-even conversion (the Go
-- specification, "Conversions between numeric types": "the result is rounded using IEEE 754
-- round-to-even rules"), as Lean's `UIntN.toFloat` and `IntN.toFloat` (C's cast to double).
/- source: runtime/go/rt/rt.go
func FloatToBits(x float64) uint64 { return math.Float64bits(x) }
-/
def goFloatToBits (x : Float) : UInt64 := x.toBits
/- source: runtime/go/rt/rt.go
func FloatOfBits(bits uint64) float64 { return Float64FromBits(bits) }
-/
def goFloatOfBits (n : UInt64) : Float := goFloatCanon (Float.ofBits n)
/- source: runtime/go/rt/rt.go
func FloatFromUint64(n uint64) float64 { return float64(n) }
-/
/- source: runtime/go/rt/rt.go
func FloatFromUint32(n uint32) float64 { return float64(n) }
-/
/- source: runtime/go/rt/rt.go
func FloatFromUint16(n uint16) float64 { return float64(n) }
-/
/- source: runtime/go/rt/rt.go
func FloatFromUint8(n uint8) float64   { return float64(n) }
-/
def goUToFloat : Nat → Nat → Float
  | 8, n => (UInt8.ofNat n).toFloat
  | 16, n => (UInt16.ofNat n).toFloat
  | 32, n => (UInt32.ofNat n).toFloat
  | 64, n => (UInt64.ofNat n).toFloat
  | _, _ => 0
/- source: runtime/go/rt/rt.go
func FloatFromInt64(n int64) float64   { return float64(n) }
-/
/- source: runtime/go/rt/rt.go
func FloatFromInt32(n int32) float64   { return float64(n) }
-/
/- source: runtime/go/rt/rt.go
func FloatFromInt16(n int16) float64   { return float64(n) }
-/
/- source: runtime/go/rt/rt.go
func FloatFromInt8(n int8) float64     { return float64(n) }
-/
def goSToFloat : Nat → Int → Float
  | 8, i => (Int8.ofInt i).toFloat
  | 16, i => (Int16.ofInt i).toFloat
  | 32, i => (Int32.ofInt i).toFloat
  | 64, i => (Int64.ofInt i).toFloat
  | _, _ => 0

/-- The runtime's float is the Lean one: equal, or both a NaN (the runtime returns its one canonical
NaN; Lean's `Float` result may carry another payload or sign, which `Float` equality does not see
and no backend's value distinguishes). -/
def FDen (x y : Float) : Prop := x = y ∨ (x.isNaN = true ∧ y.isNaN = true)

/-- A host comparison `g` denotes the IR closure `f` on the elements of `xs`: wherever the IR applies
`f` to two of them and gets a Boolean, it is `g` of them. -/
def DenotesLe (ap : Val → List Val → EvalM Val) (p : Program) (f : Val) (xs : List Val)
    (g : Val → Val → Bool) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, ∀ (s1 s2 : EvalState) (b : Bool), runM (ap f [x, y]) p s1 = .ok (.bool b, s2) → g x y = b

-- model: `strings.Join(elems, sep)` (package strings): the elements concatenated with `sep` between
-- them, as `String.intercalate`.
/- source: runtime/go/rt/rt.go
func Intercalate(sep string, xs []string) string {
	return strings.Join(xs, sep)
}
-/
def goIntercalate (sep : String) (xs : List String) : String := String.intercalate sep xs

-- model: `[]uint8(s)` (the Go specification, "Conversions to and from a string type"): the bytes of
-- the string, which is the UTF-8 text Lean's `String.toUTF8` gives.
def goStrBytes (s : String) : List Nat := s.toUTF8.toList.map fun b => b.toNat

/- source: runtime/go/rt/rt.go
func PanicUnless[T any](ok bool, msg string, v T) T {
	if !ok {
		fmt.Fprintln(os.Stderr, msg)
	}
	return v
}
-/
-- model: `fmt.Fprintln` writes its operands and a newline to the writer and returns the count and
-- an error, which the statement discards; the `if` is a statement, so the function returns `v`
-- whether `ok` holds or not (the Go specification, "If statements"). The message takes no part in the value.
def goPanicUnless {α β : Type} (_ok : Bool) (_msg : β) (v : α) : α := v

-- model: `[]rune(s)` (the Go specification, "Conversions from string to a slice of runes"): the
-- string's Unicode code points, in order. A Lean string is well-formed, so no byte is replaced
-- by U+FFFD.
def goRunes (s : String) : List Char := s.toList

-- model: `uint32(c)` for a `rune` (the Go specification, "Conversions between integer types"): a
-- code point is a non-negative `int32`, so the conversion keeps its value.
def goCharU32 (c : Char) : Nat := c.val.toNat

/-- A host closure `g` denotes the IR closure `f` for a right fold: wherever the IR applies `f`
to an element and an accumulator (in that order) and returns, `g` returns that value. -/
def Denotes2R (ap : Val → List Val → EvalM Val) (p : Program) (f : Val) (xs : List Val)
    (g : Val → Val → Val) : Prop :=
  ∀ x ∈ xs, ∀ a, ∀ (s1 s2 : EvalState) (y : Val), runM (ap f [x, a]) p s1 = .ok (y, s2) → g x a = y

/-- A host closure `g` denotes the IR closure `f` on the pairs `zip` makes. -/
def DenotesZ (ap : Val → List Val → EvalM Val) (p : Program) (f : Val) (xs ys : List Val)
    (g : Val → Val → Val) : Prop :=
  ∀ q ∈ xs.zip ys, ∀ (s1 s2 : EvalState) (y : Val), runM (ap f [q.1, q.2]) p s1 = .ok (y, s2) → g q.1 q.2 = y

/-! ## The link of each primitive -/

def NatBin (op : Prim) (rt : GoNat → GoNat → GoNat) : Prop :=
  ∀ (a b : GoNat), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.nat a.val, .nat b.val]) p s = .ok (v, s') → (rt a b).Ok ∧ v = .nat (rt a b).val

def NatRel (op : Prim) (rt : GoNat → GoNat → Bool) : Prop :=
  ∀ (a b : GoNat), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.nat a.val, .nat b.val]) p s = .ok (v, s') → v = .bool (rt a b)

def IntBin (op : Prim) (rt : GoInt → GoInt → GoInt) : Prop :=
  ∀ (a b : GoInt), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.int a.val, .int b.val]) p s = .ok (v, s') → (rt a b).Ok ∧ v = .int (rt a b).val

def IntRel (op : Prim) (rt : GoInt → GoInt → Bool) : Prop :=
  ∀ (a b : GoInt), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.int a.val, .int b.val]) p s = .ok (v, s') → v = .bool (rt a b)

def BoolUn (op : Prim) (rt : Bool → Bool) : Prop :=
  ∀ (a : Bool) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.bool a]) p s = .ok (v, s') → v = .bool (rt a)

def BoolBin (op : Prim) (rt : Bool → Bool → Bool) : Prop :=
  ∀ (a b : Bool) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.bool a, .bool b]) p s = .ok (v, s') → v = .bool (rt a b)

/-- A binary float primitive is the runtime's `f`, assuming the canonical NaN is a NaN. -/
def FBin (op : FloatPrim) (f : Float → Float → Float) : Prop :=
  goCanonNaN.isNaN = true → ∀ (a b : Float) (ap : Val → List Val → EvalM Val) (p : Program)
    (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.float op) [.float a, .float b]) p s = .ok (v, s') → ∃ r, v = .float r ∧ FDen (f a b) r

/-- A unary float primitive is the runtime's `f`. -/
def FUn (op : FloatPrim) (f : Float → Float) : Prop :=
  goCanonNaN.isNaN = true → ∀ (a : Float) (ap : Val → List Val → EvalM Val) (p : Program)
    (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.float op) [.float a]) p s = .ok (v, s') → ∃ r, v = .float r ∧ FDen (f a) r

/-- A float comparison is the host's `f`. -/
def FRel (op : FloatPrim) (f : Float → Float → Bool) : Prop :=
  ∀ (a b : Float) (ap : Val → List Val → EvalM Val) (p : Program)
    (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.float op) [.float a, .float b]) p s = .ok (v, s') → v = .bool (f a b)

/-- A float predicate is the runtime's `f`. -/
def FPred (op : FloatPrim) (f : Float → Bool) : Prop :=
  ∀ (a : Float) (ap : Val → List Val → EvalM Val) (p : Program)
    (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.float op) [.float a]) p s = .ok (v, s') → v = .bool (f a)

/-- `FloatFromUintN`: the integer's conversion. -/
def FromU (w : Nat) (op : FloatPrim) : Prop :=
  ∀ (n : Nat) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.float op) [.uint w n]) p s = .ok (v, s') → v = .float (goUToFloat w n)

/-- `FloatFromIntN`. -/
def FromS (w : Nat) (op : FloatPrim) : Prop :=
  ∀ (i : Int) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.float op) [.sint w i]) p s = .ok (v, s') → v = .float (goSToFloat w i)

/-- The link of a float primitive (the others are not linked). -/
def GoLinkF : FloatPrim → Prop
  | .to_bits => ∀ (a : Float) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap (.float .to_bits) [.float a]) p s = .ok (v, s') → v = .uint 64 (goFloatToBits a).toNat
  | .of_bits => goCanonNaN.isNaN = true → ∀ (n : Nat) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap (.float .of_bits) [.uint 64 n]) p s = .ok (v, s') →
      ∃ r, v = .float r ∧ FDen (goFloatOfBits (UInt64.ofNat n)) r
  | .from_uint8 => FromU 8 .from_uint8
  | .from_uint16 => FromU 16 .from_uint16
  | .from_uint32 => FromU 32 .from_uint32
  | .from_uint64 => FromU 64 .from_uint64
  | .from_int8 => FromS 8 .from_int8
  | .from_int16 => FromS 16 .from_int16
  | .from_int32 => FromS 32 .from_int32
  | .from_int64 => FromS 64 .from_int64
  | .add => FBin .add goFloatAdd
  | .sub => FBin .sub goFloatSub
  | .mul => FBin .mul goFloatMul
  | .div => FBin .div goFloatDiv
  | .neg => (∀ x : Float, x.isNaN = true → (Float.neg x).isNaN = true) → FUn .neg goFloatNeg
  | .abs => FUn .abs goFloatAbs
  | .sqrt => FUn .sqrt goFloatSqrt
  | .floor => FUn .floor goFloatFloor
  | .ceil => FUn .ceil goFloatCeil
  | .eq => FRel .eq (fun a b => Float.beq a b)
  | .lt => FRel .lt (fun a b => decide (a < b))
  | .le => FRel .le (fun a b => decide (a ≤ b))
  | .is_nan => FPred .is_nan goFloatIsNaN
  | .is_inf => FPred .is_inf goFloatIsInf
  | _ => False

/-- The link of an unsigned fixed-width primitive. -/
def GoLinkU : Nat → String → Prop
  | w, "add" => UBin "add" w (goUAdd w)
  | w, "sub" => UBin "sub" w (goUSub w)
  | w, "mul" => UBin "mul" w (goUMul w)
  | w, "div" => UBin "div" w goUDiv
  | w, "mod" => UBin "mod" w goUMod
  | w, "eq" => URel "eq" w goUEq
  | w, "lt" => URel "lt" w goULt
  | w, "le" => URel "le" w goULe
  | w, "and" => UBin "and" w goUAnd
  | w, "or" => UBin "or" w goUOr
  | w, "xor" => UBin "xor" w goUXor
  | w, "shl" => UBin "shl" w (goUShl w)
  | w, "shr" => UBin "shr" w (goUShr w)
  | w, "not" => wOk w → ∀ (a : Nat), a < 2 ^ w → ∀ (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap (.uint w "not") [.uint w a]) p s = .ok (v, s') → v = .uint w (goUNot w a)
  | w, "to_nat" => wOk w → ∀ (x : Nat), x < 2 ^ w → ∀ (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap (.uint w "to_nat") [.uint w x]) p s = .ok (v, s') →
      (goUToNat x).Ok ∧ v = .nat (goUToNat x).val
  | w, "of_nat" => wOk w → ∀ (a : GoNat), a.Ok → ∀ (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap (.uint w "of_nat") [.nat a.val]) p s = .ok (v, s') →
      v = .uint w (goUOfNat w a)
  | _, _ => False

-- model: the conversion `intT(x)` of a signed integer `x` to `intT` keeps its low T bits, two's
-- complement (the Go specification, "Conversions between numeric types": "When converting between
-- integer types, if the value is a signed integer, it is sign extended to implicit infinite
-- precision; otherwise it is zero extended. It is then truncated to fit in the result type's
-- size"); in range it is the identity.
def goSConv (t : Nat) (i : Int) : Int := wrapS t i

-- model: `Int{small: n}` is the Int whose value is `n` (rt.go `Int`): `small` its value, no `big`.
-- model: `int64(a)` of a signed integer `a` is its sign extension (the Go specification,
-- "Conversions between numeric types"), and `uint64(a)` of a non-negative one is its value.
/- source: runtime/go/rt/rt.go
func IntOf(n int64) Int { return Int{small: n} }
-/
def goIntOf (i : Int) : GoInt := ⟨i, none⟩
/- source: runtime/go/rt/rt.go
func SIntToNat[T Signed](a T) Nat {
	if a < 0 {
		return Nat{}
	}
	return NatOf(uint64(a))
}
-/
def goSIntToNat (i : Int) : GoNat := if i < 0 then ⟨0, none⟩ else ⟨i.toNat, none⟩

-- model: `+`, `-`, `*` on `intN` wrap in two's complement at the width N and `a / b` truncates toward
-- zero (the Go specification, "Arithmetic operators", "Integer overflow": "the resulting value exists and
-- is deterministically defined by the signed integer representation"; "if the dividend x is the most
-- negative value for the int type of x, the quotient q = x / -1 is equal to x"), as at `int64`.
def goSAddW (w : Nat) (a b : Int) : Int := wrapS w (a + b)
def goSSubW (w : Nat) (a b : Int) : Int := wrapS w (a - b)
def goSMulW (w : Nat) (a b : Int) : Int := wrapS w (a * b)
/- source: runtime/go/rt/rt.go
func SDiv[T Signed](a, b T) T {
	if b == 0 {
		return 0
	}
	return a / b
}
-/
def goSDivW (w : Nat) (a b : Int) : Int := if b = 0 then 0 else wrapS w (goQuo a b)

/-- A binary `sintN` primitive is the host's `f` (on operands in range). -/
def SBinW (w : Nat) (op : String) (f : Int → Int → Int) : Prop :=
  ∀ (a b : Int), -2 ^ (w - 1) ≤ a → a < 2 ^ (w - 1) → -2 ^ (w - 1) ≤ b → b < 2 ^ (w - 1) →
    ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.sint w op) [.sint w a, .sint w b]) p s = .ok (v, s') → v = .sint w (f a b)

/-- A `sintN` comparison is the host's `f`. -/
def SRelW (w : Nat) (op : String) (f : Int → Int → Bool) : Prop :=
  ∀ (a b : Int), -2 ^ (w - 1) ≤ a → a < 2 ^ (w - 1) → -2 ^ (w - 1) ≤ b → b < 2 ^ (w - 1) →
    ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.sint w op) [.sint w a, .sint w b]) p s = .ok (v, s') → v = .bool (f a b)

-- model: `-x` on `intN` is `0 - x` wrapped at the width, `^x` is `-1 ^ x`, that is `-x - 1` (the Go
-- specification, "Arithmetic operators": "-x is 0 - x", "^x is m ^ x with m = -1 for signed x"; "Integer
-- overflow"), and `uintN(x)` of a signed integer keeps its low N bits (the specification, "Conversions between
-- numeric types": sign extended, then truncated).
def goSNegW (w : Nat) (a : Int) : Int := wrapS w (-a)
def goSNotW (w : Nat) (a : Int) : Int := wrapS w (-a - 1)
def goSToUint (w : Nat) (a : Int) : Nat := (a % 2 ^ w).toNat

/-- A unary `sintN` primitive is the host's `f` (on an operand in range). -/
def SUnW (w : Nat) (op : String) (f : Int → Int) : Prop :=
  ∀ (a : Int), -2 ^ (w - 1) ≤ a → a < 2 ^ (w - 1) →
    ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.sint w op) [.sint w a]) p s = .ok (v, s') → v = .sint w (f a)

/-- `sintN_to_uint`. -/
def SToUint (w : Nat) : Prop :=
  ∀ (a : Int), -2 ^ (w - 1) ≤ a → a < 2 ^ (w - 1) →
    ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap (.sint w "to_uint") [.sint w a]) p s = .ok (v, s') → v = .uint w (goSToUint w a)

/-- A signed width Go has (`int8` .. `int64`). -/
def SConv (s t : Nat) (op : String) : Prop :=
  ∀ (i : Int), -2 ^ (s - 1) ≤ i → i < 2 ^ (s - 1) → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
    (st st' : EvalState) (v : Val),
    runM (evalPrim ap (.sint s op) [.sint s i]) p st = .ok (v, st') → v = .sint t (goSConv t i)

/-- `sintN_to_int`: `IntOf(int64(x))`. -/
def SToInt (w : Nat) : Prop :=
  ∀ (i : Int), -2 ^ (w - 1) ≤ i → i < 2 ^ (w - 1) → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
    (st st' : EvalState) (v : Val),
    runM (evalPrim ap (.sint w "to_int") [.sint w i]) p st = .ok (v, st') →
    (goIntOf i).Ok ∧ v = .int (goIntOf i).val

/-- `sintN_to_nat`: `SIntToNat(x)`. -/
def SToNat (w : Nat) : Prop :=
  ∀ (i : Int), -2 ^ (w - 1) ≤ i → i < 2 ^ (w - 1) → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
    (st st' : EvalState) (v : Val),
    runM (evalPrim ap (.sint w "to_nat") [.sint w i]) p st = .ok (v, st') →
    (goSIntToNat i).Ok ∧ v = .nat (goSIntToNat i).val

/-- `sintN_of_nat`: `intN(n.Low64())`. -/
def SOfNat (w : Nat) : Prop :=
  ∀ (a : GoNat), a.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (st st' : EvalState) (v : Val),
    runM (evalPrim ap (.sint w "of_nat") [.nat a.val]) p st = .ok (v, st') →
    v = .sint w (wrapS w (natLow64 a))

/-- `sintN_of_int`: `SintOfInt[intN](x)`. -/
def SOfInt (w : Nat) : Prop :=
  ∀ (a : GoInt), a.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program) (st st' : EvalState) (v : Val),
    runM (evalPrim ap (.sint w "of_int") [.int a.val]) p st = .ok (v, st') →
    v = .sint w (wrapS w (bigMod a.view (2 ^ 64)))

/-- The link of a signed fixed-width primitive (only `int64`, Go's native signed type). -/
def GoLinkS : Nat → String → Prop
  | 64, "add" => SBin "add" goSAdd
  | 64, "sub" => SBin "sub" goSSub
  | 64, "mul" => SBin "mul" goSMul
  | 64, "div" => SBin "div" sDiv
  | 64, "mod" => SBin "mod" sMod
  | 64, "eq" => SRel "eq" goSEq
  | 64, "lt" => SRel "lt" goSLt
  | 64, "le" => SRel "le" goSLe
  | w, "add" => SBinW w "add" (goSAddW w)
  | w, "sub" => SBinW w "sub" (goSSubW w)
  | w, "mul" => SBinW w "mul" (goSMulW w)
  | w, "div" => SBinW w "div" (goSDivW w)
  | w, "mod" => SBinW w "mod" sMod
  | w, "eq" => SRelW w "eq" goSEq
  | w, "lt" => SRelW w "lt" goSLt
  | w, "le" => SRelW w "le" goSLe
  | w, "neg" => SUnW w "neg" (goSNegW w)
  | w, "not" => SUnW w "not" (goSNotW w)
  | w, "to_uint" => SToUint w
  | s, "to_sint8" => SConv s 8 "to_sint8"
  | s, "to_sint16" => SConv s 16 "to_sint16"
  | s, "to_sint32" => SConv s 32 "to_sint32"
  | s, "to_sint64" => SConv s 64 "to_sint64"
  | w, "to_int" => SToInt w
  | w, "to_nat" => SToNat w
  | w, "of_nat" => SOfNat w
  | w, "of_int" => SOfInt w
  | _, _ => False

/-- The link of each primitive (`False` for one not linked). -/
def GoLink : Prim → Prop
  | .nat_add => NatBin .nat_add natAdd
  | .nat_sub => NatBin .nat_sub natSub
  | .nat_mul => NatBin .nat_mul natMul
  | .nat_div => NatBin .nat_div natDiv
  | .nat_mod => NatBin .nat_mod natMod
  | .nat_eq => NatRel .nat_eq goNatEq ∧ ∀ (a : GoNat), a.Ok → ∀ (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .nat_eq [.nat a.val, .nat 0]) p s = .ok (v, s') → v = .bool (natIsZero a)
  | .nat_lt => NatRel .nat_lt natLt
  | .nat_le => NatRel .nat_le natLe
  | .int_add => IntBin .int_add intAdd
  | .int_sub => IntBin .int_sub intSub
  | .int_mul => IntBin .int_mul intMul
  | .int_div => IntBin .int_div intDiv
  | .int_mod => IntBin .int_mod intMod
  | .int_eq => IntRel .int_eq goIntEq
  | .int_lt => IntRel .int_lt intLt
  | .int_le => IntRel .int_le intLe
  | .list_nil => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .list_nil []) p s = .ok (v, s') → v = .list (goSliceLit [])
  | .list_cons => ∀ (h : Val) (t : List Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap .list_cons [h, .list t]) p s = .ok (v, s') → v = .list (goCons h t)
  | .bool_not => BoolUn .bool_not goNot
  | .bool_and => BoolBin .bool_and goAnd
  | .bool_or => BoolBin .bool_or goOr
  | .option_some => ∀ (a : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .option_some [a]) p s = .ok (v, s') → v = .opt (goSome a).denote
  | .option_none => ∀ (z : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .option_none []) p s = .ok (v, s') → v = .opt (goNone z).denote
  | .option_is_some => ∀ (o : GoOption Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .option_is_some [.opt o.denote]) p s = .ok (v, s') → v = .bool (goIsSome o)
  | .option_is_none => ∀ (o : GoOption Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .option_is_none [.opt o.denote]) p s = .ok (v, s') → v = .bool (goIsNone o)
  | .option_get_d => ∀ (o : GoOption Val) (d : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap .option_get_d [.opt o.denote, d]) p s = .ok (v, s') → v = goGetD o d
  | .prod_mk => ∀ (a b : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .prod_mk [a, b]) p s = .ok (v, s') →
        v = .prod (goPairOf a b).fst (goPairOf a b).snd
  | .prod_fst => ∀ (a b : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .prod_fst [.prod a b]) p s = .ok (v, s') → v = goFst (goPairOf a b)
  | .prod_snd => ∀ (a b : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .prod_snd [.prod a b]) p s = .ok (v, s') → v = goSnd (goPairOf a b)
  | .list_length => ∀ (xs : List Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .list_length [.list xs]) p s = .ok (v, s') →
        (goLen xs).Ok ∧ v = .nat (goLen xs).val
  | .array_size => ∀ (xs : List Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .array_size [.array xs.toArray]) p s = .ok (v, s') →
        (goLen xs).Ok ∧ v = .nat (goLen xs).val
  | .list_is_empty => ∀ (xs : List Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .list_is_empty [.list xs]) p s = .ok (v, s') → v = .bool (goLenIsZero xs)
  | .list_append => ∀ (xs ys : List Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .list_append [.list xs, .list ys]) p s = .ok (v, s') →
        v = .list (goConcat xs ys)
  | .string_append => ∀ (a b : String) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .string_append [.str a, .str b]) p s = .ok (v, s') → v = .str (goStrCat a b)
  | .string_intercalate => ∀ (sep : String) (xs : List String) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .string_intercalate [.str sep, .list (xs.map Val.str)]) p s = .ok (v, s') →
      v = .str (goIntercalate sep xs)
  | .string_to_utf8 => ∀ (a : String) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .string_to_utf8 [.str a]) p s = .ok (v, s') →
      v = .array ((goStrBytes a).map fun b => Val.uint 8 b).toArray
  | .string_singleton => ∀ (c : Char) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .string_singleton [.char c]) p s = .ok (v, s') → v = .str (goStrOfRune c)
  | .string_eq => ∀ (a b : String) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .string_eq [.str a, .str b]) p s = .ok (v, s') → v = .bool (goStrEq a b)
  | .list_map => ∀ (f : Val) (xs : List Val) (g : Val → Val) (z : Val) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), Denotes1 ap p f xs g →
      runM (evalPrim ap .list_map [f, .list xs]) p s = .ok (v, s') → v = .list (goMapFn xs g z)
  | .list_foldl => ∀ (f init : Val) (xs : List Val) (g : Val → Val → Val)
      (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      Denotes2 ap p f xs g →
      runM (evalPrim ap .list_foldl [f, init, .list xs]) p s = .ok (v, s') → v = goFoldl xs init g
  | .list_filter => ∀ (f : Val) (xs : List Val) (g : Val → Bool) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), DenotesP ap p f xs g →
      runM (evalPrim ap .list_filter [f, .list xs]) p s = .ok (v, s') → v = .list (goFilter xs g)
  | .list_all => ∀ (xs : List Val) (f : Val) (g : Val → Bool) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), DenotesQ ap p f xs g →
      runM (evalPrim ap .list_all [.list xs, f]) p s = .ok (v, s') → v = .bool (goAll xs g)
  | .list_any => ∀ (xs : List Val) (f : Val) (g : Val → Bool) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), DenotesQ ap p f xs g →
      runM (evalPrim ap .list_any [.list xs, f]) p s = .ok (v, s') → v = .bool (goAny xs g)
  | .array_foldl =>
      (∀ (f init : Val) (xs : List Val) (a b : GoNat) (g : Val → Val → Val)
        (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
        a.Ok → b.Ok → GoLen xs.length → Denotes2 ap p f xs g →
        runM (evalPrim ap .array_foldl [f, init, .array xs.toArray, .nat a.val, .nat b.val]) p s = .ok (v, s') →
        v = goFoldl (sliceExtract xs a b) init g) ∧
      -- the whole array (`Foldl`, when the range is `0` to the array's size)
      (∀ (f init : Val) (xs : List Val) (g : Val → Val → Val)
        (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
        Denotes2 ap p f xs g →
        runM (evalPrim ap .array_foldl [f, init, .array xs.toArray, .nat 0, .nat xs.length]) p s = .ok (v, s') →
        v = goFoldl xs init g)
  | .array_all =>       (∀ (xs : List Val) (f : Val) (a b : GoNat) (g : Val → Bool) (ap : Val → List Val → EvalM Val)
        (p : Program) (s s' : EvalState) (v : Val), a.Ok → b.Ok → GoLen xs.length → DenotesQ ap p f xs g →
        runM (evalPrim ap .array_all [.array xs.toArray, f, .nat a.val, .nat b.val]) p s = .ok (v, s') →
        v = .bool (goAll (sliceExtract xs a b) g)) ∧
      (∀ (xs : List Val) (f : Val) (g : Val → Bool) (ap : Val → List Val → EvalM Val)
        (p : Program) (s s' : EvalState) (v : Val), DenotesQ ap p f xs g →
        runM (evalPrim ap .array_all [.array xs.toArray, f, .nat 0, .nat xs.length]) p s = .ok (v, s') →
        v = .bool (goAll xs g))
  | .array_any =>       (∀ (xs : List Val) (f : Val) (a b : GoNat) (g : Val → Bool) (ap : Val → List Val → EvalM Val)
        (p : Program) (s s' : EvalState) (v : Val), a.Ok → b.Ok → GoLen xs.length → DenotesQ ap p f xs g →
        runM (evalPrim ap .array_any [.array xs.toArray, f, .nat a.val, .nat b.val]) p s = .ok (v, s') →
        v = .bool (goAny (sliceExtract xs a b) g)) ∧
      (∀ (xs : List Val) (f : Val) (g : Val → Bool) (ap : Val → List Val → EvalM Val)
        (p : Program) (s s' : EvalState) (v : Val), DenotesQ ap p f xs g →
        runM (evalPrim ap .array_any [.array xs.toArray, f, .nat 0, .nat xs.length]) p s = .ok (v, s') →
        v = .bool (goAny xs g))
  | .array_filter =>
      (∀ (f : Val) (xs : List Val) (a b : GoNat) (g : Val → Bool) (ap : Val → List Val → EvalM Val)
        (p : Program) (s s' : EvalState) (v : Val), a.Ok → b.Ok → GoLen xs.length → DenotesP ap p f xs g →
        runM (evalPrim ap .array_filter [f, .array xs.toArray, .nat a.val, .nat b.val]) p s = .ok (v, s') →
        v = .array (goFilter (sliceExtract xs a b) g).toArray) ∧
      (∀ (f : Val) (xs : List Val) (g : Val → Bool) (ap : Val → List Val → EvalM Val)
        (p : Program) (s s' : EvalState) (v : Val), DenotesP ap p f xs g →
        runM (evalPrim ap .array_filter [f, .array xs.toArray, .nat 0, .nat xs.length]) p s = .ok (v, s') →
        v = .array (goFilter xs g).toArray)
  | .list_filter_map => ∀ (f : Val) (xs : List Val) (g : Val → GoOption Val)
      (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      Denotes1 ap p f xs (fun x => .opt (g x).denote) →
      runM (evalPrim ap .list_filter_map [f, .list xs]) p s = .ok (v, s') → v = .list (goFilterMap xs g)
  | .array_modify => ∀ (xs : List Val) (i : GoNat) (f : Val) (g : Val → Val) (hl : GoLen xs.length)
      (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      i.Ok → Denotes1 ap p f xs g →
      runM (evalPrim ap .array_modify [.array xs.toArray, .nat i.val, f]) p s = .ok (v, s') →
      v = .array (goModify xs i g).toArray
  | .array_set => ∀ (xs : List Val) (i : GoNat) (x : Val) (hl : GoLen xs.length)
      (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      i.Ok →
      runM (evalPrim ap .array_set [.array xs.toArray, .nat i.val, x]) p s = .ok (v, s') →
      v = .array (goSetA xs i x).toArray
  | .list_merge_sort => ∀ (xs : List Val) (f : Val) (g : Val → Val → Bool) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), GoLen xs.length → DenotesLe ap p f xs g →
      runM (evalPrim ap .list_merge_sort [.list xs, f]) p s = .ok (v, s') → v = .list (goMergeSort g xs)
  | .list_find => ∀ (f : Val) (xs : List Val) (g : Val → Bool) (z : Val) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), DenotesP ap p f xs g →
      runM (evalPrim ap .list_find [f, .list xs]) p s = .ok (v, s') → v = .opt (goFind xs g z).denote
  | .list_partition => ∀ (f : Val) (xs : List Val) (g : Val → Bool) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), DenotesP ap p f xs g →
      runM (evalPrim ap .list_partition [f, .list xs]) p s = .ok (v, s') →
      v = .prod (.list (goPartition xs g).1) (.list (goPartition xs g).2)
  | .list_foldr => ∀ (f init : Val) (xs : List Val) (g : Val → Val → Val) (d : Val)
      (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      Denotes2R ap p f xs g →
      runM (evalPrim ap .list_foldr [f, init, .list xs]) p s = .ok (v, s') → v = goFoldr xs init g d
  | .list_zip => ∀ (xs ys : List Val) (z : GoPair Val Val) (da db : Val) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .list_zip [.list xs, .list ys]) p s = .ok (v, s') →
      v = .list ((goZip xs ys z da db).map fun q => .prod q.fst q.snd)
  | .list_zip_with => ∀ (f : Val) (xs ys : List Val) (g : Val → Val → Val) (z da db : Val)
      (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      DenotesZ ap p f xs ys g →
      runM (evalPrim ap .list_zip_with [f, .list xs, .list ys]) p s = .ok (v, s') →
      v = .list (goZipWith xs ys g z da db)
  | .list_head => ∀ (xs : List Val) (z : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .list_head [.list xs]) p s = .ok (v, s') →
      v = .opt (goHead xs z).denote
  | .list_last => ∀ (xs : List Val) (z : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .list_last [.list xs]) p s = .ok (v, s') →
      v = .opt (goLast xs z).denote
  | .list_head_d => ∀ (xs : List Val) (d : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val),
      runM (evalPrim ap .list_head_d [.list xs, d]) p s = .ok (v, s') → v = goHeadD xs d
  | .list_reverse => ∀ (xs : List Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .list_reverse [.list xs]) p s = .ok (v, s') →
      v = .list (goReverse xs)
  | .list_take => ∀ (n : GoNat) (xs : List Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), n.Ok → GoLen xs.length →
      runM (evalPrim ap .list_take [.nat n.val, .list xs]) p s = .ok (v, s') → v = .list (sliceTake xs n)
  | .list_dropn => ∀ (n : GoNat) (xs : List Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), n.Ok → GoLen xs.length →
      runM (evalPrim ap .list_dropn [.nat n.val, .list xs]) p s = .ok (v, s') → v = .list (sliceDrop xs n)
  | .list_erase_idx => ∀ (xs : List Val) (i : GoNat) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), i.Ok → GoLen xs.length →
      runM (evalPrim ap .list_erase_idx [.list xs, .nat i.val]) p s = .ok (v, s') →
      v = .list (sliceEraseIdx xs i)
  | .list_range => ∀ (a : GoNat), a.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .list_range [.nat a.val]) p s = .ok (v, s') →
      ∀ r, goRangeNat a = some r → (∀ x ∈ r, x.Ok) ∧ v = .list (r.map fun x => .nat x.val)
  | .array_push => ∀ (xs : List Val) (x : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .array_push [.array xs.toArray, x]) p s = .ok (v, s') →
      v = .array (goPush xs x).toArray
  | .string_to_list => ∀ (t : String) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .string_to_list [.str t]) p s = .ok (v, s') →
      v = .list ((goRunes t).map Val.char)
  | .panic_unless => ∀ (ok : Bool) (m e : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .panic_unless [.bool ok, m, e]) p s = .ok (v, s') →
      v = goPanicUnless ok m e
  | .list_get_bang => ∀ (t : Name) (c : String) (fs : List (String × Val)) (d a : Val) (xs : List Val)
      (i : GoNat) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      fs.lookup "default" = some d → (a = .array xs.toArray ∨ a = .list xs) → i.Ok → GoLen xs.length →
      runM (evalPrim ap .list_get_bang [.rec_ t c fs, a, .nat i.val]) p s = .ok (v, s') →
      v = sliceGetD xs i d
  | .char_val => ∀ (c : Char) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .char_val [.char c]) p s = .ok (v, s') → v = .uint 32 (goCharU32 c)
  | .array_get_d => ∀ (xs : List Val) (i : GoNat) (d : Val) (ap : Val → List Val → EvalM Val)
      (p : Program) (s s' : EvalState) (v : Val), i.Ok → GoLen xs.length →
      runM (evalPrim ap .array_get_d [.array xs.toArray, .nat i.val, d]) p s = .ok (v, s') →
      v = sliceGetD xs i d
  | .array_extract => ∀ (xs : List Val) (a b : GoNat) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), a.Ok → b.Ok → GoLen xs.length →
      runM (evalPrim ap .array_extract [.array xs.toArray, .nat a.val, .nat b.val]) p s = .ok (v, s') →
      v = .array (sliceExtract xs a b).toArray
  | .list_sum =>
      (∀ (l : List GoNat), (∀ x ∈ l, x.Ok) → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
        (s s' : EvalState) (v : Val),
        runM (evalPrim ap .list_sum [.list (l.map fun x => Val.nat x.val)]) p s = .ok (v, s') →
        (goSumNat l).Ok ∧ v = .nat (goSumNat l).val) ∧
      (∀ (l : List GoInt), (∀ x ∈ l, x.Ok) → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
        (s s' : EvalState) (v : Val),
        runM (evalPrim ap .list_sum [.list (l.map fun x => Val.int x.val)]) p s = .ok (v, s') →
        (goSumInt l).Ok ∧ (v = .int (goSumInt l).val ∨ (l = [] ∧ v = .nat 0)))
  | .option_map => ∀ (f : Val) (o : GoOption Val) (g : Val → Val) (z : Val)
      (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      Denotes1 ap p f o.denote.toList g →
      runM (evalPrim ap .option_map [f, .opt o.denote]) p s = .ok (v, s') →
      v = .opt (optionMap o g z).denote
  | .except_ok => ∀ (a zε : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .except_ok [a]) p s = .ok (v, s') → v = .exc (goOk zε a).denote
  | .except_error => ∀ (a zα : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .except_error [a]) p s = .ok (v, s') → v = .exc (goErr zα a).denote
  | .nat_repr => ∀ (a : GoNat), a.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .nat_repr [.nat a.val]) p s = .ok (v, s') →
      v = .str (goNatString a)
  | .int_repr => ∀ (a : GoInt), a.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .int_repr [.int a.val]) p s = .ok (v, s') →
      v = .str (goIntString a)
  | .string_length => ∀ (t : String) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .string_length [.str t]) p s = .ok (v, s') →
      (goStrLength t).Ok ∧ v = .nat (goStrLength t).val
  | .string_push => ∀ (a : String) (c : Char) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .string_push [.str a, .char c]) p s = .ok (v, s') →
      v = .str (goStrPush a c)
  | .char_eq => ∀ (c d : Char) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .char_eq [.char c, .char d]) p s = .ok (v, s') →
      v = .bool (goRuneEq c d)
  | .char_lt => ∀ (c d : Char) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .char_lt [.char c, .char d]) p s = .ok (v, s') →
      v = .bool (goRuneLt c d)
  | .char_le => ∀ (c d : Char) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .char_le [.char c, .char d]) p s = .ok (v, s') →
      v = .bool (goRuneLe c d)
  | .char_to_nat => ∀ (c : Char) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .char_to_nat [.char c]) p s = .ok (v, s') →
      (goCharToNat c).Ok ∧ v = .nat (goCharToNat c).val
  | .char_of_nat => ∀ (a : GoNat), a.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .char_of_nat [.nat a.val]) p s = .ok (v, s') →
      v = .char (Char.ofNat (goCharOfNat a))
  | .int_of_nat => ∀ (a : GoNat), a.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .int_of_nat [.nat a.val]) p s = .ok (v, s') →
      (natToInt a).Ok ∧ v = .int (natToInt a).val
  | .int_neg => ∀ (a : GoInt), a.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .int_neg [.int a.val]) p s = .ok (v, s') →
      (intNeg a).Ok ∧ v = .int (intNeg a).val
  | .int_to_nat => ∀ (a : GoInt), a.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .int_to_nat [.int a.val]) p s = .ok (v, s') →
      (intToNat a).Ok ∧ v = .nat (intToNat a).val
  | .int_nat_abs => ∀ (a : GoInt), a.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .int_nat_abs [.int a.val]) p s = .ok (v, s') →
      (intNatAbs a).Ok ∧ v = .nat (intNatAbs a).val
  | .uint w op => GoLinkU w op
  | .nat_max => NatBin .nat_max natMax
  | .nat_land => NatBin .nat_land natAnd
  | .nat_lor => NatBin .nat_lor natOr
  | .nat_xor => NatBin .nat_xor natXor
  | .nat_min => NatBin .nat_min natMin
  | .nat_shl => ∀ (a b : GoNat), a.Ok → b.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .nat_shl [.nat a.val, .nat b.val]) p s = .ok (v, s') →
      ∀ r, natShl a b = some r → r.Ok ∧ v = .nat r.val
  | .nat_shr => ∀ (a b : GoNat), a.Ok → b.Ok → (a.big ≠ none → bigBitLen a.val < 2 ^ 63) →
      ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .nat_shr [.nat a.val, .nat b.val]) p s = .ok (v, s') →
      (natShr a b).Ok ∧ v = .nat (natShr a b).val
  | .nat_pow => ∀ (a e : GoNat), a.Ok → e.Ok → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .nat_pow [.nat a.val, .nat e.val]) p s = .ok (v, s') →
      ∀ r, natPow a e = some r → r.Ok ∧ v = .nat r.val
  | .sint b op => GoLinkS b op
  | .float op => GoLinkF op
  | _ => False

section
variable {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v : Val}

theorem nat_bin {op : Prim} {rt : GoNat → GoNat → GoNat} {f : Nat → Nat → Nat}
    (harm : ∀ {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (f x y) ∧ s' = s)
    (hspec : ∀ {a b : GoNat}, a.Ok → b.Ok → (rt a b).Ok ∧ (rt a b).val = f a.val b.val)
    {a b : GoNat} (ha : a.Ok) (hb : b.Ok)
    (h : runM (evalPrim ap op [.nat a.val, .nat b.val]) p s = .ok (v, s')) :
    (rt a b).Ok ∧ v = .nat (rt a b).val := by
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  obtain ⟨hok, hval⟩ := hspec ha hb
  exact ⟨hok, by rw [hv, hval]⟩

theorem intV_int {x y : Int} (h : IntV (.int y) x) : x = y := by
  rcases h with h | ⟨n, hn, _⟩
  · cases h; rfl
  · cases hn

theorem int_bin {op : Prim} {rt : GoInt → GoInt → GoInt} {f : Int → Int → Int}
    (harm : ∀ {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, IntV a x ∧ IntV b y ∧ v = .int (f x y) ∧ s' = s)
    (hspec : ∀ {a b : GoInt}, a.Ok → b.Ok → (rt a b).Ok ∧ (rt a b).val = f a.val b.val)
    {a b : GoInt} (ha : a.Ok) (hb : b.Ok)
    (h : runM (evalPrim ap op [.int a.val, .int b.val]) p s = .ok (v, s')) :
    (rt a b).Ok ∧ v = .int (rt a b).val := by
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx, intV_int hy] at hv
  obtain ⟨hok, hval⟩ := hspec ha hb
  exact ⟨hok, by rw [hv, hval]⟩

theorem arms_list_cons_list {h : Val} {t : List Val}
    (hr : runM (evalPrimArms ap .list_cons [h, .list t]) p s = .ok (v, s')) : v = .list (h :: t) := by
  unfold evalPrimArms at hr
  dsimp only at hr
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ hr
  have h1' : (Except.ok ((t, false), s) : Res (List Val × Bool)) = .ok ((xs, arr), s1) := h1
  cases h1'
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  rfl

theorem arms_bool_bin {op : Prim} {f : Bool → Bool → Bool} {x y : Bool}
    (hbody : ∀ {a b : Val}, runM (evalPrimArms ap op [a, b]) p s =
      runM (do let x ← boolOf a; let y ← boolOf b; pure (Val.bool (f x y)) : EvalM Val) p s)
    (hr : runM (evalPrimArms ap op [.bool x, .bool y]) p s = .ok (v, s')) : v = .bool (f x y) := by
  rw [hbody] at hr
  obtain ⟨x', y', s1, s2, hx, hy, rfl, -⟩ := bin_arm hr
  obtain ⟨hx', rfl⟩ := boolOf_ok' hx
  obtain ⟨hy', rfl⟩ := boolOf_ok' hy
  cases hx'; cases hy'
  rfl

end

/-! ## The table, entry by entry -/

theorem link_nat_add : GoLink .nat_add := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_add (fun ha hb => natAdd_correct _ _ ha hb) ha hb h
theorem link_nat_sub : GoLink .nat_sub := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_sub (fun ha hb => natSub_correct _ _ ha hb) ha hb h
theorem link_nat_mul : GoLink .nat_mul := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_mul (fun ha hb => natMul_correct _ _ ha hb) ha hb h
theorem link_nat_div : GoLink .nat_div := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_div (fun ha hb => natDiv_correct _ _ ha hb) ha hb h
theorem link_nat_mod : GoLink .nat_mod := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_mod (fun ha hb => natMod_correct _ _ ha hb) ha hb h

theorem link_nat_eq : GoLink .nat_eq := by
  constructor
  · intro a b ha hb ap p s s' v h
    obtain ⟨x, y, hx, hy, hv, -⟩ := arms_nat_eq (evalPrim_ok _ _ _ _ _ _ _ h)
    cases hx; cases hy
    rw [hv, goNatEq_spec ha hb]
  · intro a ha ap p s s' v h
    obtain ⟨x, y, hx, hy, hv, -⟩ := arms_nat_eq (evalPrim_ok _ _ _ _ _ _ _ h)
    cases hx; cases hy
    rw [hv, natEq_zero ha]

theorem link_nat_lt : GoLink .nat_lt := by
  intro a b _ _ ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_nat_lt (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv, natLt_spec]

theorem link_nat_le : GoLink .nat_le := by
  intro a b _ _ ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_nat_le (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv, natLe_spec]

theorem link_int_add : GoLink .int_add := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_add (fun ha hb => intAdd_correct _ _ ha hb) ha hb h
theorem link_int_sub : GoLink .int_sub := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_sub (fun ha hb => intSub_correct _ _ ha hb) ha hb h
theorem link_int_mul : GoLink .int_mul := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_mul (fun ha hb => intMul_correct _ _ ha hb) ha hb h
theorem link_int_div : GoLink .int_div := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_div (fun ha hb => intDiv_correct _ _ ha hb) ha hb h
theorem link_int_mod : GoLink .int_mod := fun _ _ ha hb _ _ _ _ _ h =>
  int_bin arms_int_mod (fun ha hb => intMod_correct _ _ ha hb) ha hb h

theorem link_int_eq : GoLink .int_eq := by
  intro a b ha hb ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_int_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx, intV_int hy] at hv
  rw [hv, goIntEq_spec ha hb]

theorem link_int_lt : GoLink .int_lt := by
  intro a b _ _ ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_int_lt (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx, intV_int hy] at hv
  rw [hv, intLt_spec]

theorem link_int_le : GoLink .int_le := by
  intro a b _ _ ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_int_le (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx, intV_int hy] at hv
  rw [hv, intLe_spec]

theorem link_list_nil : GoLink .list_nil := fun _ _ _ _ _ h =>
  (arms_list_nil (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem link_list_cons : GoLink .list_cons := fun _ _ _ _ _ _ _ h =>
  arms_list_cons_list (evalPrim_ok _ _ _ _ _ _ _ h)

theorem link_bool_not : GoLink .bool_not := by
  intro a ap p s s' v h
  obtain ⟨x, hx, hv, -⟩ := arms_bool_not (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx
  exact hv

theorem link_bool_and : GoLink .bool_and := fun _ _ _ _ _ _ _ h =>
  arms_bool_bin (f := goAnd) (fun {_ _} => by unfold evalPrimArms; rfl) (evalPrim_ok _ _ _ _ _ _ _ h)

theorem link_bool_or : GoLink .bool_or := fun _ _ _ _ _ _ _ h =>
  arms_bool_bin (f := goOr) (fun {_ _} => by unfold evalPrimArms; rfl) (evalPrim_ok _ _ _ _ _ _ _ h)


/-! ### Options, pairs, slices, strings -/

/-- An arm that returns at once. -/
theorem arms_pure {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v r : Val}
    {op : Prim} {args : List Val} (hbody : evalPrimArms ap op args = pure r)
    (h : runM (evalPrim ap op args) p s = .ok (v, s')) : v = r := by
  have h' := evalPrim_ok _ _ _ _ _ _ _ h
  rw [hbody] at h'
  exact (runM_pure_ok' h').1

theorem denote_some {o : GoOption Val} : (o.denote).isSome = goIsSome o := by
  unfold GoOption.denote goIsSome; cases o.some <;> rfl

theorem link_option_some : GoLink .option_some := fun a _ _ _ _ _ h =>
  arms_pure (by unfold evalPrimArms; rfl) h
theorem link_option_none : GoLink .option_none := fun _ _ _ _ _ _ h =>
  arms_pure (by unfold evalPrimArms; rfl) h
theorem link_option_is_some : GoLink .option_is_some := by
  intro o ap p s s' v h
  rw [arms_pure (by unfold evalPrimArms; rfl) h, denote_some]
theorem link_option_is_none : GoLink .option_is_none := by
  intro o ap p s s' v h
  rw [arms_pure (by unfold evalPrimArms; rfl) h]
  unfold GoOption.denote goIsNone; cases o.some <;> rfl
theorem link_option_get_d : GoLink .option_get_d := by
  intro o d ap p s s' v h
  rw [arms_pure (by unfold evalPrimArms; rfl) h]
  unfold GoOption.denote goGetD; cases o.some <;> rfl
theorem link_prod_mk : GoLink .prod_mk := fun _ _ _ _ _ _ _ h =>
  arms_pure (by unfold evalPrimArms; rfl) h
theorem link_prod_fst : GoLink .prod_fst := fun _ _ _ _ _ _ _ h =>
  arms_pure (by unfold evalPrimArms; rfl) h
theorem link_prod_snd : GoLink .prod_snd := fun _ _ _ _ _ _ _ h =>
  arms_pure (by unfold evalPrimArms; rfl) h
theorem link_list_length : GoLink .list_length := by
  intro xs ap p s s' v h
  rw [arms_pure (by unfold evalPrimArms; rfl) h]
  exact ⟨(natOf_spec _).1, by rw [goLen, (natOf_spec _).2]⟩
theorem link_array_size : GoLink .array_size := by
  intro xs ap p s s' v h
  obtain ⟨l, hxs, hv, -⟩ := arms_array_size (evalPrim_ok _ _ _ _ _ _ _ h)
  have : l = xs := by
    rcases hxs with h1 | h1
    · cases h1
    · have h2 : xs.toArray = l.toArray := by injection h1
      have := congrArg Array.toList h2
      simpa using this.symm
  subst this
  exact ⟨(natOf_spec _).1, by rw [hv, goLen, (natOf_spec _).2]⟩

theorem link_list_is_empty : GoLink .list_is_empty := by
  intro xs ap p s s' v h
  rw [arms_pure (by unfold evalPrimArms; rfl) h]
  unfold goLenIsZero; cases xs <;> rfl
theorem link_list_append : GoLink .list_append := fun _ _ _ _ _ _ _ h =>
  arms_pure (by unfold evalPrimArms; rfl) h
theorem link_string_append : GoLink .string_append := fun _ _ _ _ _ _ _ h =>
  arms_pure (by unfold evalPrimArms; rfl) h
theorem link_string_eq : GoLink .string_eq := fun _ _ _ _ _ _ _ h =>
  arms_pure (by unfold evalPrimArms; rfl) h


/-! ### Closures, lists, arrays, text and numbers -/

open Correctness.EndToEnd (UBin URel Denotes1 Denotes2 DenotesP DenotesQ mapM_denotes foldlM_denotes keep_denotes
  filter_zip mapM_det charOf_ok' optOf_ok')

theorem link_list_map : GoLink .list_map := by
  intro f xs g z ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h
  dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have h1' : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases h1'
  obtain ⟨rs, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  have := mapM_denotes xs s rs s2 hd h3
  rw [this, goMapFn_eq]
  rfl

theorem link_list_foldl : GoLink .list_foldl := by
  intro f init xs g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h
  dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have h1' : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases h1'
  rw [goFoldl_eq]
  exact foldlM_denotes xs init s v s' hd h2

theorem link_list_filter : GoLink .list_filter := by
  intro f xs g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨keep, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  have := keep_denotes xs s keep s2 hd h3
  subst this
  show _ = Val.list (goFilter xs g)
  rw [goFilter_eq, ← filter_zip]
  rfl

theorem link_list_all : GoLink .list_all := by
  intro xs f g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨keep, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  have := keep_denotes xs s keep s2 hd h3
  subst this
  rw [goAll_eq]
  rw [List.all_map]; rfl

theorem link_list_any : GoLink .list_any := by
  intro xs f g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨keep, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  have := keep_denotes xs s keep s2 hd h3
  subst this
  rw [goAny_eq]
  rw [List.any_map]; rfl

theorem link_list_head : GoLink .list_head := by
  intro xs z ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok (x, s1) := hx
  cases e1
  rw [hv, goHead_denote]

theorem link_list_last : GoLink .list_last := by
  intro xs z ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok (x, s1) := hx
  cases e1
  rw [hv, goLast_denote]

theorem link_list_head_d : GoLink .list_head_d := by
  intro xs d ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨as, a1⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((as, a1), s1) := h1
  cases e1
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  rw [goHeadD_eq]

theorem link_list_reverse : GoLink .list_reverse := by
  intro xs ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  rw [goReverse_eq]
  rfl

theorem link_list_take : GoLink .list_take := by
  intro n xs ap p s s' v hn hl h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨k, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨hk, -⟩ := natOf_ok h3
  cases hk
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  rw [sliceTake_eq xs hn hl]
  rfl

theorem link_list_dropn : GoLink .list_dropn := by
  intro n xs ap p s s' v hn hl h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨k, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨hk, -⟩ := natOf_ok h3
  cases hk
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  rw [sliceDrop_eq xs hn hl]
  rfl

theorem link_list_erase_idx : GoLink .list_erase_idx := by
  intro xs i ap p s s' v hi hl h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨k, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨hk, -⟩ := natOf_ok h3
  cases hk
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  rw [sliceEraseIdx_eq xs hi hl]
  rfl

theorem link_list_range : GoLink .list_range := by
  intro a ha ap p s s' v h r hr
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  cases hxa
  obtain ⟨-, hr'⟩ := goRangeNat_spec a ha r hr
  subst hr'
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact (natOf_spec i).1
  · rw [hv]
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp [(natOf_spec i).2]

theorem link_array_push : GoLink .array_push := by
  intro xs x ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨arr, s1, h1, hv, -⟩ := un_arm h
  obtain ⟨rfl, -⟩ := runM_pure_ok' (show runM (pure xs.toArray : EvalM (Array Val)) p s = .ok (arr, s1) from h1)
  rw [hv]
  show Val.array (xs.toArray.push x) = Val.array (goPush xs x).toArray
  rw [goPush_eq]
  simp

theorem link_array_get_d : GoLink .array_get_d := by
  intro xs i d ap p s s' v hi hl h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨arr, n, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨rfl, -⟩ := runM_pure_ok' (show runM (pure xs.toArray : EvalM (Array Val)) p s = .ok (arr, s1) from hx)
  obtain ⟨hn, -⟩ := natOf_ok hy
  cases hn
  rw [hv, sliceGetD_eq xs hi hl d]
  simp [List.getD_eq_getElem?_getD]

theorem link_string_to_list : GoLink .string_to_list := fun _ _ _ _ _ _ h =>
  arms_pure (by unfold evalPrimArms; rfl) h
theorem link_panic_unless : GoLink .panic_unless := fun _ _ _ _ _ _ _ _ h =>
  arms_pure (by unfold evalPrimArms; rfl) h
theorem link_char_val : GoLink .char_val := fun _ _ _ _ _ _ h =>
  arms_pure (by unfold evalPrimArms; rfl) h

theorem link_list_get_bang : GoLink .list_get_bang := by
  intro t c fs d a xs i ap p s s' v hd ha hi hl h
  have e : runM (evalPrimArms ap .list_get_bang [.rec_ t c fs, a, .nat i.val]) p s =
      .ok (xs[i.val]?.getD d, s) := by
    rcases ha with rfl | rfl
    all_goals
      unfold evalPrimArms; dsimp only [seqOf, Leanto.IR.Eval.natOf]
      simp only [pure_bind]
      cases hx : xs[i.val]? with
      | some w => rfl
      | none => simp only [hd]; rfl
  have h' := evalPrim_ok _ _ _ _ _ _ _ h
  rw [e] at h'
  rw [← (Prod.mk.inj (Except.ok.inj h')).1, sliceGetD_eq xs hi hl d]
  simp [List.getD_eq_getElem?_getD]

theorem link_array_extract : GoLink .array_extract := by
  intro xs a b ap p s s' v ha hb hl h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨arr, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨rfl, -⟩ := runM_pure_ok' (show runM (pure xs.toArray : EvalM (Array Val)) p s = .ok (arr, s1) from h1)
  obtain ⟨i, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨hi, -⟩ := natOf_ok h3
  cases hi
  obtain ⟨j, s3, h5, h6⟩ := runM_bind_inv _ _ _ _ _ _ h4
  obtain ⟨hj, -⟩ := natOf_ok h5
  cases hj
  obtain ⟨rfl, -⟩ := runM_pure_ok' h6
  rw [sliceExtract_eq xs ha hb hl]
  show Val.array (xs.toArray.extract a.val b.val) = _
  congr 1
  apply Array.toList_inj.mp
  simp [Array.toList_extract]

theorem link_list_sum : GoLink .list_sum := by
  constructor
  · intro l hl ap p s s' v h
    have h := evalPrim_ok _ _ _ _ _ _ _ h
    unfold evalPrimArms at h; dsimp only at h
    obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    have e1 : (Except.ok (((l.map fun x => Val.nat x.val), false), s) : Res (List Val × Bool)) =
        .ok ((ys, arr), s1) := h1
    cases e1
    obtain ⟨hok, hval⟩ := goSumNat_spec l hl
    cases l with
    | nil =>
      simp only [List.map_nil] at h2
      obtain ⟨rfl, -⟩ := runM_pure_ok' h2
      exact ⟨hok, rfl⟩
    | cons x l =>
      simp only [List.map_cons] at h2
      obtain ⟨ns, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
      obtain ⟨rfl, -⟩ := runM_pure_ok' h4
      have hm := mapM_det (g := fun u : Val => match u with | .nat n => n | _ => 0)
        ((x :: l).map fun x => Val.nat x.val) s ns s2
        (by
          intro u hu s1' s2' y hy
          obtain ⟨a, -, rfl⟩ := List.mem_map.mp hu
          obtain ⟨hu', -⟩ := natOf_ok hy
          cases hu'
          rfl) h3
      refine ⟨hok, ?_⟩
      rw [hm]
      simp only [List.map_cons, List.map_map] at hval ⊢
      congr 1
      rw [hval]
      rfl
  · intro l hl ap p s s' v h
    have h := evalPrim_ok _ _ _ _ _ _ _ h
    unfold evalPrimArms at h; dsimp only at h
    obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    have e1 : (Except.ok (((l.map fun x => Val.int x.val), false), s) : Res (List Val × Bool)) =
        .ok ((ys, arr), s1) := h1
    cases e1
    obtain ⟨hok, hval⟩ := goSumInt_spec l hl
    cases l with
    | nil =>
      simp only [List.map_nil] at h2
      obtain ⟨rfl, -⟩ := runM_pure_ok' h2
      exact ⟨hok, Or.inr ⟨rfl, rfl⟩⟩
    | cons x l =>
      simp only [List.map_cons] at h2
      obtain ⟨ns, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
      obtain ⟨rfl, -⟩ := runM_pure_ok' h4
      have hm := mapM_det (g := fun u : Val => match u with | .int n => n | _ => 0)
        ((x :: l).map fun x => Val.int x.val) s ns s2
        (by
          intro u hu s1' s2' y hy
          obtain ⟨a, -, rfl⟩ := List.mem_map.mp hu
          obtain ⟨hu', -⟩ := intOf_ok hy
          rcases hu' with hu' | ⟨n, hn, _⟩
          · cases hu'; rfl
          · cases hn) h3
      refine ⟨hok, Or.inl ?_⟩
      rw [hm]
      simp only [List.map_cons, List.map_map] at hval ⊢
      congr 1
      rw [hval]
      rfl

theorem link_option_map : GoLink .option_map := by
  intro f o g z ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨hxo, -⟩ := optOf_ok' hx
  cases hxo
  rw [optionMap_denote]
  cases ho : o.denote with
  | none =>
    rw [ho] at h2
    simp only at h2
    obtain ⟨rfl, -⟩ := runM_pure_ok' h2
    rfl
  | some a =>
    rw [ho] at h2 hd
    simp only at h2
    obtain ⟨y, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, -⟩ := runM_pure_ok' h4
    have := hd a (by simp) s1 s2 y h3
    show _ = Val.opt (some (g a))
    rw [this]

theorem link_except_ok : GoLink .except_ok := by
  intro a zε ap p s s' v h
  obtain ⟨hv, -⟩ := arms_except_ok (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [hv]; rfl

theorem link_except_error : GoLink .except_error := by
  intro a zα ap p s s' v h
  obtain ⟨hv, -⟩ := arms_except_error (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [hv]; rfl

theorem link_nat_repr : GoLink .nat_repr := by
  intro a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  cases hxa
  rw [hv, goNatString_spec ha]

theorem link_int_repr : GoLink .int_repr := by
  intro a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  obtain ⟨hxa, -⟩ := intOf_ok hx
  rw [intV_int hxa] at hv
  rw [hv, goIntString_spec ha]

theorem link_string_length : GoLink .string_length := by
  intro t ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  obtain ⟨hxs, -⟩ := strOf_ok hx
  cases hxs
  obtain ⟨hok, hval⟩ := goStrLength_spec t
  exact ⟨hok, by rw [hv, hval]⟩

theorem link_string_push : GoLink .string_push := by
  intro a c ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨hxa, -⟩ := strOf_ok hx
  obtain ⟨hyb, -⟩ := charOf_ok' hy
  cases hxa; cases hyb
  rw [hv]
  show Val.str (a.push c) = Val.str (a ++ String.singleton c)
  rw [String.push_eq_append]

theorem link_char_eq : GoLink .char_eq := by
  intro c d ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_char_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv]
  unfold goRuneEq
  congr 1

theorem link_char_lt : GoLink .char_lt := by
  intro c d ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨hxa, -⟩ := charOf_ok' hx
  obtain ⟨hyb, -⟩ := charOf_ok' hy
  cases hxa; cases hyb
  rw [hv]
  rfl

theorem link_char_le : GoLink .char_le := by
  intro c d ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨hxa, -⟩ := charOf_ok' hx
  obtain ⟨hyb, -⟩ := charOf_ok' hy
  cases hxa; cases hyb
  rw [hv]
  rfl

theorem link_char_to_nat : GoLink .char_to_nat := by
  intro c ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  obtain ⟨hxc, -⟩ := charOf_ok' hx
  cases hxc
  obtain ⟨hok, hval⟩ := natOf_spec c.toNat
  exact ⟨hok, by rw [hv]; unfold goCharToNat; rw [hval]⟩

theorem link_char_of_nat : GoLink .char_of_nat := by
  intro a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  cases hxa
  rw [hv, goCharOfNat_spec ha]

theorem link_int_of_nat : GoLink .int_of_nat := by
  intro a ha ap p s s' v h
  obtain ⟨x, hx, hv, -⟩ := arms_int_of_nat (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx
  obtain ⟨hok, hval⟩ := natToInt_correct a ha
  exact ⟨hok, by rw [hv, hval]; rfl⟩

theorem link_int_neg : GoLink .int_neg := by
  intro a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, hv, -⟩ := un_arm h
  obtain ⟨hxa, -⟩ := intOf_ok hx
  have ex : x = a.val := intV_int hxa
  obtain ⟨hok, hval⟩ := intNeg_correct a ha
  exact ⟨hok, by rw [hv, hval, ex]; rfl⟩

theorem link_int_to_nat : GoLink .int_to_nat := by
  intro a ha ap p s s' v h
  obtain ⟨x, hx, hv, -⟩ := arms_int_to_nat (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx] at hv
  obtain ⟨hok, hval⟩ := intToNat_correct a ha
  exact ⟨hok, by rw [hv, hval]⟩

theorem link_int_nat_abs : GoLink .int_nat_abs := by
  intro a ha ap p s s' v h
  obtain ⟨x, hx, hv, -⟩ := arms_int_nat_abs (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_int hx] at hv
  obtain ⟨hok, hval⟩ := intNatAbs_correct a ha
  exact ⟨hok, by rw [hv, hval]⟩

theorem link_nat_max : GoLink .nat_max := by
  intro a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  obtain ⟨hyb, -⟩ := natOf_ok hy
  cases hxa; cases hyb
  unfold natMax
  rw [natLe_spec]
  by_cases hle : a.val ≤ b.val
  · rw [if_pos (by simpa using hle)]
    exact ⟨hb, by rw [hv]; simp [Nat.max_def, hle]⟩
  · rw [if_neg (by simpa using hle)]
    exact ⟨ha, by rw [hv]; simp [Nat.max_def, hle]⟩

theorem link_nat_min : GoLink .nat_min := by
  intro a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  obtain ⟨hyb, -⟩ := natOf_ok hy
  cases hxa; cases hyb
  unfold natMin
  rw [natLe_spec]
  by_cases hle : a.val ≤ b.val
  · rw [if_pos (by simpa using hle)]
    exact ⟨ha, by rw [hv]; simp [Nat.min_def, hle]⟩
  · rw [if_neg (by simpa using hle)]
    exact ⟨hb, by rw [hv]; simp [Nat.min_def, hle]⟩

theorem link_nat_pow : GoLink .nat_pow := by
  intro a e ha he ap p s s' v h r hr
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  obtain ⟨hyb, -⟩ := natOf_ok hy
  cases hxa; cases hyb
  obtain ⟨hok, hval⟩ := natPow_correct a e ha he r hr
  exact ⟨hok, by rw [hv, hval]; rfl⟩


/-! ### Unsigned fixed-width integers -/

theorem goUDiv_eq (a b : Nat) : goUDiv a b = a / b := by
  unfold goUDiv uDiv goQuo
  by_cases hb : b = 0
  · subst hb; simp
  · rw [if_neg (by exact_mod_cast hb)]
    rw [← Int.ofNat_tdiv]; exact Int.toNat_natCast (a / b)

theorem goUMod_eq (a b : Nat) : goUMod a b = a % b := by
  unfold goUMod uMod goRem
  by_cases hb : b = 0
  · subst hb; simp
  · rw [if_neg (by exact_mod_cast hb)]
    rw [← Int.ofNat_tmod]; exact Int.toNat_natCast (a % b)

theorem link_uint_add (w : Nat) : GoLink (.uint w "add") := by
  show GoLinkU w "add"
  simp only [GoLinkU, UBin, URel]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "add") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hadd, hmul, hsub, hdiv, hmod, hlt, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hadd]; rfl

theorem link_uint_sub (w : Nat) : GoLink (.uint w "sub") := by
  show GoLinkU w "sub"
  simp only [GoLinkU, UBin, URel]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "sub") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hadd, hmul, hsub, hdiv, hmod, hlt, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hsub a b ha hb]; congr 1; show _ = (a + 2 ^ w - b) % 2 ^ w; congr 1; omega

theorem link_uint_mul (w : Nat) : GoLink (.uint w "mul") := by
  show GoLinkU w "mul"
  simp only [GoLinkU, UBin, URel]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "mul") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hadd, hmul, hsub, hdiv, hmod, hlt, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hmul]; rfl

theorem link_uint_div (w : Nat) : GoLink (.uint w "div") := by
  show GoLinkU w "div"
  simp only [GoLinkU, UBin, URel]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "div") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hadd, hmul, hsub, hdiv, hmod, hlt, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hdiv a b ha hb, goUDiv_eq]

theorem link_uint_mod (w : Nat) : GoLink (.uint w "mod") := by
  show GoLinkU w "mod"
  simp only [GoLinkU, UBin, URel]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "mod") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hadd, hmul, hsub, hdiv, hmod, hlt, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hmod a b ha hb, goUMod_eq]

theorem link_uint_eq (w : Nat) : GoLink (.uint w "eq") := by
  show GoLinkU w "eq"
  simp only [GoLinkU, UBin, URel]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "eq") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hadd, hmul, hsub, hdiv, hmod, hlt, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rfl

theorem link_uint_lt (w : Nat) : GoLink (.uint w "lt") := by
  show GoLinkU w "lt"
  simp only [GoLinkU, UBin, URel]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "lt") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hadd, hmul, hsub, hdiv, hmod, hlt, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hlt a b ha hb]; rfl

theorem link_uint_le (w : Nat) : GoLink (.uint w "le") := by
  show GoLinkU w "le"
  simp only [GoLinkU, UBin, URel]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "le") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hadd, hmul, hsub, hdiv, hmod, hlt, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hle a b ha hb]; rfl

theorem uops8_bits : ∃ o, uops 8 = some o ∧
    (∀ a b, a < 2 ^ 8 → b < 2 ^ 8 → o.land a b = a &&& b) ∧
    (∀ a b, a < 2 ^ 8 → b < 2 ^ 8 → o.lor a b = a ||| b) ∧
    (∀ a b, a < 2 ^ 8 → b < 2 ^ 8 → o.xor a b = a ^^^ b) ∧
    (∀ a b, a < 2 ^ 8 → b < 2 ^ 8 → o.shl a b = (a <<< (b % 8)) % 2 ^ 8) ∧
    (∀ a b, a < 2 ^ 8 → b < 2 ^ 8 → o.shr a b = a >>> (b % 8)) ∧
    (∀ a, a < 2 ^ 8 → o.cpl a = 2 ^ 8 - 1 - a) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt8, x.land y = x &&& y from fun _ _ => rfl, UInt8.toNat_and,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt8, x.lor y = x ||| y from fun _ _ => rfl, UInt8.toNat_or,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt8, x.xor y = x ^^^ y from fun _ _ => rfl, UInt8.toNat_xor,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt8, x.shiftLeft y = x <<< y from fun _ _ => rfl, UInt8.toNat_shiftLeft,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt8, x.shiftRight y = x >>> y from fun _ _ => rfl, UInt8.toNat_shiftRight,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a ha
    simp only [mkUOps, show ∀ x : UInt8, x.complement = ~~~x from fun _ => rfl, UInt8.toNat_not,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha]

theorem uops16_bits : ∃ o, uops 16 = some o ∧
    (∀ a b, a < 2 ^ 16 → b < 2 ^ 16 → o.land a b = a &&& b) ∧
    (∀ a b, a < 2 ^ 16 → b < 2 ^ 16 → o.lor a b = a ||| b) ∧
    (∀ a b, a < 2 ^ 16 → b < 2 ^ 16 → o.xor a b = a ^^^ b) ∧
    (∀ a b, a < 2 ^ 16 → b < 2 ^ 16 → o.shl a b = (a <<< (b % 16)) % 2 ^ 16) ∧
    (∀ a b, a < 2 ^ 16 → b < 2 ^ 16 → o.shr a b = a >>> (b % 16)) ∧
    (∀ a, a < 2 ^ 16 → o.cpl a = 2 ^ 16 - 1 - a) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt16, x.land y = x &&& y from fun _ _ => rfl, UInt16.toNat_and,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt16, x.lor y = x ||| y from fun _ _ => rfl, UInt16.toNat_or,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt16, x.xor y = x ^^^ y from fun _ _ => rfl, UInt16.toNat_xor,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt16, x.shiftLeft y = x <<< y from fun _ _ => rfl, UInt16.toNat_shiftLeft,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt16, x.shiftRight y = x >>> y from fun _ _ => rfl, UInt16.toNat_shiftRight,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a ha
    simp only [mkUOps, show ∀ x : UInt16, x.complement = ~~~x from fun _ => rfl, UInt16.toNat_not,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt ha]

theorem uops32_bits : ∃ o, uops 32 = some o ∧
    (∀ a b, a < 2 ^ 32 → b < 2 ^ 32 → o.land a b = a &&& b) ∧
    (∀ a b, a < 2 ^ 32 → b < 2 ^ 32 → o.lor a b = a ||| b) ∧
    (∀ a b, a < 2 ^ 32 → b < 2 ^ 32 → o.xor a b = a ^^^ b) ∧
    (∀ a b, a < 2 ^ 32 → b < 2 ^ 32 → o.shl a b = (a <<< (b % 32)) % 2 ^ 32) ∧
    (∀ a b, a < 2 ^ 32 → b < 2 ^ 32 → o.shr a b = a >>> (b % 32)) ∧
    (∀ a, a < 2 ^ 32 → o.cpl a = 2 ^ 32 - 1 - a) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt32, x.land y = x &&& y from fun _ _ => rfl, UInt32.toNat_and,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt32, x.lor y = x ||| y from fun _ _ => rfl, UInt32.toNat_or,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt32, x.xor y = x ^^^ y from fun _ _ => rfl, UInt32.toNat_xor,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt32, x.shiftLeft y = x <<< y from fun _ _ => rfl, UInt32.toNat_shiftLeft,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt32, x.shiftRight y = x >>> y from fun _ _ => rfl, UInt32.toNat_shiftRight,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a ha
    simp only [mkUOps, show ∀ x : UInt32, x.complement = ~~~x from fun _ => rfl, UInt32.toNat_not,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha]

theorem uops64_bits : ∃ o, uops 64 = some o ∧
    (∀ a b, a < 2 ^ 64 → b < 2 ^ 64 → o.land a b = a &&& b) ∧
    (∀ a b, a < 2 ^ 64 → b < 2 ^ 64 → o.lor a b = a ||| b) ∧
    (∀ a b, a < 2 ^ 64 → b < 2 ^ 64 → o.xor a b = a ^^^ b) ∧
    (∀ a b, a < 2 ^ 64 → b < 2 ^ 64 → o.shl a b = (a <<< (b % 64)) % 2 ^ 64) ∧
    (∀ a b, a < 2 ^ 64 → b < 2 ^ 64 → o.shr a b = a >>> (b % 64)) ∧
    (∀ a, a < 2 ^ 64 → o.cpl a = 2 ^ 64 - 1 - a) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt64, x.land y = x &&& y from fun _ _ => rfl, UInt64.toNat_and,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt64, x.lor y = x ||| y from fun _ _ => rfl, UInt64.toNat_or,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt64, x.xor y = x ^^^ y from fun _ _ => rfl, UInt64.toNat_xor,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt64, x.shiftLeft y = x <<< y from fun _ _ => rfl, UInt64.toNat_shiftLeft,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt64, x.shiftRight y = x >>> y from fun _ _ => rfl, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a ha
    simp only [mkUOps, show ∀ x : UInt64, x.complement = ~~~x from fun _ => rfl, UInt64.toNat_not,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha]

theorem uops_bits {w : Nat} (hw : wOk w) : ∃ o, uops w = some o ∧
    (∀ a b, a < 2 ^ w → b < 2 ^ w → o.land a b = a &&& b) ∧
    (∀ a b, a < 2 ^ w → b < 2 ^ w → o.lor a b = a ||| b) ∧
    (∀ a b, a < 2 ^ w → b < 2 ^ w → o.xor a b = a ^^^ b) ∧
    (∀ a b, a < 2 ^ w → b < 2 ^ w → o.shl a b = (a <<< (b % w)) % 2 ^ w) ∧
    (∀ a b, a < 2 ^ w → b < 2 ^ w → o.shr a b = a >>> (b % w)) ∧
    (∀ a, a < 2 ^ w → o.cpl a = 2 ^ w - 1 - a) := by
  rcases wOk_cases hw with rfl | rfl | rfl | rfl
  · exact uops8_bits
  · exact uops16_bits
  · exact uops32_bits
  · exact uops64_bits

theorem link_uint_and (w : Nat) : GoLink (.uint w "and") := by
  show GoLinkU w "and"
  simp only [GoLinkU, UBin]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "and") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hand, hor, hxor, hshl, hshr, hcpl⟩ := uops_bits hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hand a b ha hb]
  rfl

theorem link_uint_or (w : Nat) : GoLink (.uint w "or") := by
  show GoLinkU w "or"
  simp only [GoLinkU, UBin]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "or") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hand, hor, hxor, hshl, hshr, hcpl⟩ := uops_bits hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hor a b ha hb]
  rfl

theorem link_uint_xor (w : Nat) : GoLink (.uint w "xor") := by
  show GoLinkU w "xor"
  simp only [GoLinkU, UBin]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "xor") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hand, hor, hxor, hshl, hshr, hcpl⟩ := uops_bits hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hxor a b ha hb]
  rfl

theorem link_uint_shl (w : Nat) : GoLink (.uint w "shl") := by
  show GoLinkU w "shl"
  simp only [GoLinkU, UBin]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "shl") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hand, hor, hxor, hshl, hshr, hcpl⟩ := uops_bits hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hshl a b ha hb]
  rfl

theorem link_uint_shr (w : Nat) : GoLink (.uint w "shr") := by
  show GoLinkU w "shr"
  simp only [GoLinkU, UBin]
  intro hw a b ha hb ap p s s' v h
  have h2 := arms_uint2 (o := "shr") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hand, hor, hxor, hshl, hshr, hcpl⟩ := uops_bits hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hshr a b ha hb]
  rfl

theorem link_uint_not (w : Nat) : GoLink (.uint w "not") := by
  show GoLinkU w "not"
  simp only [GoLinkU]
  intro hw a ha ap p s s' v h
  have h2 := arms_uint1 (o := "not") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, hand, hor, hxor, hshl, hshr, hcpl⟩ := uops_bits hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c, y⟩, s1, hy, hv, -⟩ := un_arm h2
  simp only [uintOf] at hy
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hy'
  rw [hv, hcpl a ha]
  rfl

theorem link_uint_to_nat (w : Nat) : GoLink (.uint w "to_nat") := by
  show GoLinkU w "to_nat"
  simp only [GoLinkU]
  intro hw x hx ap p s s' v h
  have h2 := arms_uint1 (o := "to_nat") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c, y⟩, s1, hy, hv, -⟩ := un_arm h2
  simp only [uintOf] at hy
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hy'
  obtain ⟨hok, hval⟩ := natOf_spec x
  exact ⟨hok, by rw [hv]; unfold goUToNat; rw [hval]⟩

theorem link_uint_of_nat (w : Nat) : GoLink (.uint w "of_nat") := by
  show GoLinkU w "of_nat"
  simp only [GoLinkU]
  intro hw a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAs] at h
  obtain ⟨u, hu, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h
  obtain ⟨x, s1, hx, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  cases hxa
  obtain ⟨hv, -⟩ := uintOfNat_eq hw a.val h2
  rw [hv]
  congr 1
  unfold goUOfNat
  have hw64 : w ≤ 64 := by rcases wOk_cases hw with rfl | rfl | rfl | rfl <;> omega
  rw [natLow64_eq ha, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw64)]


theorem find_zip (g : Val → Bool) :
    ∀ xs : List Val, ((xs.zip (xs.map g)).find? (·.2) |>.map (·.1)) = xs.find? g := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hg : g x <;> simp [List.zip_cons_cons, List.find?_cons, hg, ih]

theorem filter_not_zip (g : Val → Bool) :
    ∀ xs : List Val, ((xs.zip (xs.map g)).filter (!·.2) |>.map (·.1)) = xs.filter (fun x => !g x) := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hg : g x <;> simp [List.zip_cons_cons, List.filter_cons, hg, ih]

theorem foldrM_denotes {ap : Val → List Val → EvalM Val} {p : Program} {f : Val} {g : Val → Val → Val} :
    ∀ (xs : List Val) (init : Val) (s : EvalState) (v : Val) (s' : EvalState),
      Denotes2R ap p f xs g →
      runM (xs.foldrM (fun x acc => ap f [x, acc]) init) p s = .ok (v, s') →
      v = xs.foldr g init := by
  intro xs
  induction xs with
  | nil =>
    intro init s v s' _ h
    simp only [List.foldrM_nil] at h
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    rfl
  | cons x xs ih =>
    intro init s v s' hd h
    simp only [List.foldrM_cons] at h
    obtain ⟨a, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    have ha := ih init s a s1 (fun y hy a' s1' s2' z hz => hd y (List.mem_cons_of_mem _ hy) a' s1' s2' z hz) h1
    have := hd x List.mem_cons_self a s1 s' v h2
    rw [List.foldr_cons, ← ha]
    exact this.symm

theorem link_list_find : GoLink .list_find := by
  intro f xs g z ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨keep, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  have := keep_denotes xs s keep s2 hd h3
  subst this
  show _ = Val.opt _
  rw [goFind_denote, ← find_zip]

theorem link_list_partition : GoLink .list_partition := by
  intro f xs g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨keep, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  have := keep_denotes xs s keep s2 hd h3
  subst this
  show Val.prod (Val.list _) (Val.list _) = _
  rw [goPartition_eq, filter_zip, filter_not_zip]

theorem link_list_foldr : GoLink .list_foldr := by
  intro f init xs g d ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have h1' : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases h1'
  rw [goFoldr_eq]
  exact foldrM_denotes xs init s v s' hd h2

theorem link_list_zip : GoLink .list_zip := by
  intro xs ys z da db ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨as, a1⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨⟨bs, a2⟩, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((as, a1), s1) := h1
  have e2 : (Except.ok ((ys, false), s1) : Res (List Val × Bool)) = .ok ((bs, a2), s2) := h3
  cases e1; cases e2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  show Val.list _ = Val.list _
  congr 1
  have := goZip_eq xs ys z da db
  rw [← this, List.map_map]
  rfl

theorem link_list_zip_with : GoLink .list_zip_with := by
  intro f xs ys g z da db ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨as, a1⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨⟨bs, a2⟩, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((as, a1), s1) := h1
  have e2 : (Except.ok ((ys, false), s1) : Res (List Val × Bool)) = .ok ((bs, a2), s2) := h3
  cases e1; cases e2
  obtain ⟨rs, s3, h5, h6⟩ := runM_bind_inv _ _ _ _ _ _ h4
  obtain ⟨rfl, -⟩ := runM_pure_ok' h6
  have hm := mapM_det (g := fun q : Val × Val => g q.1 q.2) (xs.zip ys) _ rs s3 (by
    intro q hq t1 t2 y hy
    exact (hd q hq t1 t2 y hy).symm) h5
  rw [hm, goZipWith_eq]
  rfl


/-- `Shl` that returns a value is Lean's `n * 2^m` (a shift count too large panics in Go: no value). -/
theorem natShl_some {n m : GoNat} (hn : n.Ok) (hm : m.Ok) {r : GoNat} (h : natShl n m = some r) :
    r.Ok ∧ r.val = n.val * 2 ^ m.val := by
  by_cases hz : natIsZero n = true
  · unfold natShl at h
    rw [if_pos hz] at h
    have hr := Option.some.inj h
    subst hr
    have hv0 : n.val = 0 := (natIsZero_iff hn).mp hz
    exact ⟨hn, by rw [hv0, Nat.zero_mul]⟩
  · have hc : ¬ (m.big ≠ none ∨ m.small > 2 ^ 32 - 1) := by
      intro hc
      unfold natShl at h
      rw [if_neg hz, if_pos hc] at h
      cases h
    have hm0 : m.big = none := Classical.byContradiction fun hne => hc (Or.inl hne)
    have hms : m.small ≤ 2 ^ 32 - 1 := Classical.byContradiction fun hgt => hc (Or.inr (by omega))
    exact natShl_correct n m hn hm0 hms r h

theorem link_nat_shl : GoLink .nat_shl := by
  intro a b ha hb ap p s s' v h r hr
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  obtain ⟨hyb, -⟩ := natOf_ok hy
  cases hxa; cases hyb
  obtain ⟨hok, hval⟩ := natShl_some ha hb hr
  exact ⟨hok, by rw [hv, hval]; exact congrArg Val.nat (Nat.shiftLeft_eq a.val b.val)⟩

theorem link_nat_shr : GoLink .nat_shr := by
  intro a b ha hb hsize ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, hv, -⟩ := bin_arm h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  obtain ⟨hyb, -⟩ := natOf_ok hy
  cases hxa; cases hyb
  obtain ⟨hok, hval⟩ := natShr_correct a b ha hb hsize
  exact ⟨hok, by rw [hv, hval]; exact congrArg Val.nat (Nat.shiftRight_eq_div_pow a.val b.val)⟩


theorem denotes2_sub {ap : Val → List Val → EvalM Val} {p : Program} {f : Val} {g : Val → Val → Val}
    {xs sub : List Val} (hsub : ∀ x ∈ sub, x ∈ xs) (hd : Denotes2 ap p f xs g) : Denotes2 ap p f sub g :=
  fun a x hx => hd a x (hsub x hx)

theorem sub_mem (xs : List Val) (a b : Nat) : ∀ x ∈ (xs.drop a).take (b - a), x ∈ xs :=
  fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)

theorem link_array_foldl : GoLink .array_foldl := by
  constructor
  · intro f init xs a b g ap p s s' v ha hb hl hd h
    have h := evalPrim_ok _ _ _ _ _ _ _ h
    unfold evalPrimArms at h; dsimp only at h
    obtain ⟨arr, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨rfl, -⟩ := runM_pure_ok' (show runM (pure xs.toArray : EvalM (Array Val)) p s = .ok (arr, s1) from h1)
    obtain ⟨i, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨hi, -⟩ := natOf_ok h3
    cases hi
    obtain ⟨j, s3, h5, h6⟩ := runM_bind_inv _ _ _ _ _ _ h4
    obtain ⟨hj, -⟩ := natOf_ok h5
    cases hj
    obtain ⟨k, s4, h7, h8⟩ := runM_bind_inv _ _ _ _ _ _ h6
    obtain ⟨hk, -⟩ := natOf_ok h7
    cases hk
    rw [goFoldl_eq, sliceExtract_eq xs ha hb hl]
    exact foldlM_denotes _ init _ v s' (denotes2_sub (by simpa using sub_mem xs a.val b.val) hd) (by simpa using h8)
  · intro f init xs g ap p s s' v hd h
    have h := evalPrim_ok _ _ _ _ _ _ _ h
    unfold evalPrimArms at h; dsimp only at h
    obtain ⟨arr, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨rfl, -⟩ := runM_pure_ok' (show runM (pure xs.toArray : EvalM (Array Val)) p s = .ok (arr, s1) from h1)
    obtain ⟨i, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨hi, -⟩ := natOf_ok h3
    cases hi
    obtain ⟨j, s3, h5, h6⟩ := runM_bind_inv _ _ _ _ _ _ h4
    obtain ⟨hj, -⟩ := natOf_ok h5
    cases hj
    obtain ⟨k, s4, h7, h8⟩ := runM_bind_inv _ _ _ _ _ _ h6
    obtain ⟨hk, -⟩ := natOf_ok h7
    cases hk
    rw [goFoldl_eq]
    have e : (List.take (xs.length - 0) (List.drop 0 xs.toArray.toList)) = xs := by simp
    rw [e] at h8
    exact foldlM_denotes xs init _ v s' hd h8


theorem denotesP_sub {ap : Val → List Val → EvalM Val} {p : Program} {f : Val} {g : Val → Bool}
    {xs sub : List Val} (hsub : ∀ x ∈ sub, x ∈ xs) (hd : DenotesP ap p f xs g) : DenotesP ap p f sub g :=
  fun x hx => hd x (hsub x hx)

theorem take_drop_full (xs : List Val) : (xs.drop 0).take (xs.length - 0) = xs := by simp

theorem array_filter_run {f : Val} {xs : List Val} {s e : Nat} {g : Val → Bool}
    {ap : Val → List Val → EvalM Val} {p : Program} {st st' : EvalState} {v : Val}
    (hd : DenotesP ap p f xs g)
    (h : runM (evalPrim ap .array_filter [f, .array xs.toArray, .nat s, .nat e]) p st = .ok (v, st')) :
    v = .array (goFilter ((xs.drop s).take (e - s)) g).toArray := by
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨arr, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨rfl, hs⟩ := runM_pure_ok' (show runM (pure xs.toArray : EvalM (Array Val)) p st = .ok (arr, s1) from h1)
  subst hs
  obtain ⟨i, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨hi, hs2⟩ := natOf_ok h3
  cases hi; subst hs2
  obtain ⟨j, s3, h5, h6⟩ := runM_bind_inv _ _ _ _ _ _ h4
  obtain ⟨hj, hs3⟩ := natOf_ok h5
  cases hj; subst hs3
  obtain ⟨k, s4, h7, h8⟩ := runM_bind_inv _ _ _ _ _ _ h6
  obtain ⟨hk, hs4⟩ := natOf_ok h7
  cases hk; subst hs4
  obtain ⟨keep, s5, h9, h10⟩ := runM_bind_inv _ _ _ _ _ _ h8
  obtain ⟨rfl, -⟩ := runM_pure_ok' h10
  have := keep_denotes _ _ keep s5 (denotesP_sub (by simpa using sub_mem xs s e) hd) (by simpa using h9)
  subst this
  show Val.array _ = Val.array _
  congr 1
  rw [goFilter_eq, ← filter_zip]

theorem link_array_filter : GoLink .array_filter := by
  constructor
  · intro f xs a b g ap p s s' v ha hb hl hd h
    rw [array_filter_run hd h, ← sliceExtract_eq xs ha hb hl]
  · intro f xs g ap p s s' v hd h
    rw [array_filter_run hd h, take_drop_full]

theorem array_all_run {f : Val} {xs : List Val} {s e : Nat} {g : Val → Bool}
    {ap : Val → List Val → EvalM Val} {p : Program} {st st' : EvalState} {v : Val}
    (hd : DenotesP ap p f xs g)
    (h : runM (evalPrim ap .array_all [.array xs.toArray, f, .nat s, .nat e]) p st = .ok (v, st')) :
    v = .bool (goAll ((xs.drop s).take (e - s)) g) := by
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨arr, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨rfl, hs⟩ := runM_pure_ok' (show runM (pure xs.toArray : EvalM (Array Val)) p st = .ok (arr, s1) from h1)
  subst hs
  obtain ⟨i, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨hi, hs2⟩ := natOf_ok h3
  cases hi; subst hs2
  obtain ⟨j, s3, h5, h6⟩ := runM_bind_inv _ _ _ _ _ _ h4
  obtain ⟨hj, hs3⟩ := natOf_ok h5
  cases hj; subst hs3
  obtain ⟨k, s4, h7, h8⟩ := runM_bind_inv _ _ _ _ _ _ h6
  obtain ⟨hk, hs4⟩ := natOf_ok h7
  cases hk; subst hs4
  obtain ⟨keep, s5, h9, h10⟩ := runM_bind_inv _ _ _ _ _ _ h8
  obtain ⟨rfl, -⟩ := runM_pure_ok' h10
  have := keep_denotes _ _ keep s5 (denotesP_sub (by simpa using sub_mem xs s e) hd) (by simpa using h9)
  subst this
  show Val.bool _ = Val.bool _
  congr 1
  rw [goAll_eq]
  rw [List.all_map]; rfl

theorem link_array_all : GoLink .array_all := by
  constructor
  · intro xs f a b g ap p s s' v ha hb hl hd h
    rw [array_all_run hd h, ← sliceExtract_eq xs ha hb hl]
  · intro xs f g ap p s s' v hd h
    rw [array_all_run hd h, take_drop_full]

theorem array_any_run {f : Val} {xs : List Val} {s e : Nat} {g : Val → Bool}
    {ap : Val → List Val → EvalM Val} {p : Program} {st st' : EvalState} {v : Val}
    (hd : DenotesP ap p f xs g)
    (h : runM (evalPrim ap .array_any [.array xs.toArray, f, .nat s, .nat e]) p st = .ok (v, st')) :
    v = .bool (goAny ((xs.drop s).take (e - s)) g) := by
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨arr, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨rfl, hs⟩ := runM_pure_ok' (show runM (pure xs.toArray : EvalM (Array Val)) p st = .ok (arr, s1) from h1)
  subst hs
  obtain ⟨i, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨hi, hs2⟩ := natOf_ok h3
  cases hi; subst hs2
  obtain ⟨j, s3, h5, h6⟩ := runM_bind_inv _ _ _ _ _ _ h4
  obtain ⟨hj, hs3⟩ := natOf_ok h5
  cases hj; subst hs3
  obtain ⟨k, s4, h7, h8⟩ := runM_bind_inv _ _ _ _ _ _ h6
  obtain ⟨hk, hs4⟩ := natOf_ok h7
  cases hk; subst hs4
  obtain ⟨keep, s5, h9, h10⟩ := runM_bind_inv _ _ _ _ _ _ h8
  obtain ⟨rfl, -⟩ := runM_pure_ok' h10
  have := keep_denotes _ _ keep s5 (denotesP_sub (by simpa using sub_mem xs s e) hd) (by simpa using h9)
  subst this
  show Val.bool _ = Val.bool _
  congr 1
  rw [goAny_eq]
  rw [List.any_map]; rfl

theorem link_array_any : GoLink .array_any := by
  constructor
  · intro xs f a b g ap p s s' v ha hb hl hd h
    rw [array_any_run hd h, ← sliceExtract_eq xs ha hb hl]
  · intro xs f g ap p s s' v hd h
    rw [array_any_run hd h, take_drop_full]

theorem bmod_of_ok {a : Int} (h : SOk a) : a.bmod Int64.size = a := by
  show a.bmod (2 ^ 64) = a
  rw [← wrap64_eq_bmod]; exact wrap64_eq_self h.1 h.2

theorem sint_add_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 64 "add") [.sint 64 a, .sint 64 b]) p s =
      .ok (.sint 64 ((Int64.ofInt a).add (Int64.ofInt b)).toInt, s) := by rfl
theorem sint_sub_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 64 "sub") [.sint 64 a, .sint 64 b]) p s =
      .ok (.sint 64 ((Int64.ofInt a).sub (Int64.ofInt b)).toInt, s) := by rfl
theorem sint_mul_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 64 "mul") [.sint 64 a, .sint 64 b]) p s =
      .ok (.sint 64 ((Int64.ofInt a).mul (Int64.ofInt b)).toInt, s) := by rfl
theorem sint_div_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 64 "div") [.sint 64 a, .sint 64 b]) p s =
      .ok (.sint 64 ((Int64.ofInt a).div (Int64.ofInt b)).toInt, s) := by rfl
theorem sint_mod_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 64 "mod") [.sint 64 a, .sint 64 b]) p s =
      .ok (.sint 64 ((Int64.ofInt a).mod (Int64.ofInt b)).toInt, s) := by rfl
theorem sint_eq_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 64 "eq") [.sint 64 a, .sint 64 b]) p s =
      .ok (.bool (decide (a = b)), s) := by rfl
theorem sint_lt_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 64 "lt") [.sint 64 a, .sint 64 b]) p s =
      .ok (.bool (decide (Int64.ofInt a < Int64.ofInt b)), s) := by rfl
theorem sint_le_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 64 "le") [.sint 64 a, .sint 64 b]) p s =
      .ok (.bool (decide (Int64.ofInt a ≤ Int64.ofInt b)), s) := by rfl

theorem link_sint_add : GoLink (.sint 64 "add") := by
  show GoLinkS 64 "add"
  simp only [GoLinkS, SBin, SRel]
  intro a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint_add_run] at h
  have := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← this]
  congr 1
  show (Int64.ofInt a + Int64.ofInt b).toInt = _
  rw [Int64.toInt_add, Int64.toInt_ofInt, Int64.toInt_ofInt, bmod_of_ok ha, bmod_of_ok hb, ← wrap64_eq_bmod]
  rfl

theorem link_sint_sub : GoLink (.sint 64 "sub") := by
  show GoLinkS 64 "sub"
  simp only [GoLinkS, SBin, SRel]
  intro a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint_sub_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  congr 1
  show (Int64.ofInt a - Int64.ofInt b).toInt = _
  rw [Int64.toInt_sub, Int64.toInt_ofInt, Int64.toInt_ofInt, bmod_of_ok ha, bmod_of_ok hb, ← wrap64_eq_bmod]
  rfl

theorem link_sint_mul : GoLink (.sint 64 "mul") := by
  show GoLinkS 64 "mul"
  simp only [GoLinkS, SBin, SRel]
  intro a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint_mul_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  congr 1
  show (Int64.ofInt a * Int64.ofInt b).toInt = _
  rw [Int64.toInt_mul, Int64.toInt_ofInt, Int64.toInt_ofInt, bmod_of_ok ha, bmod_of_ok hb, ← wrap64_eq_bmod]
  rfl

theorem link_sint_div : GoLink (.sint 64 "div") := by
  show GoLinkS 64 "div"
  simp only [GoLinkS, SBin, SRel]
  intro a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint_div_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  congr 1
  exact (sDiv_correct a b ha hb).symm

theorem link_sint_mod : GoLink (.sint 64 "mod") := by
  show GoLinkS 64 "mod"
  simp only [GoLinkS, SBin, SRel]
  intro a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint_mod_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  congr 1
  exact (sMod_correct a b ha hb).symm

theorem link_sint_eq : GoLink (.sint 64 "eq") := by
  show GoLinkS 64 "eq"
  simp only [GoLinkS, SBin, SRel]
  intro a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint_eq_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  congr 1

theorem link_sint_lt : GoLink (.sint 64 "lt") := by
  show GoLinkS 64 "lt"
  simp only [GoLinkS, SBin, SRel]
  intro a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint_lt_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  congr 1
  unfold goSLt
  have e1 : (Int64.ofInt a).toInt = a := by rw [Int64.toInt_ofInt, bmod_of_ok ha]
  have e2 : (Int64.ofInt b).toInt = b := by rw [Int64.toInt_ofInt, bmod_of_ok hb]
  have := @Int64.lt_iff_toInt_lt  (Int64.ofInt a) (Int64.ofInt b)
  rw [e1, e2] at this
  exact decide_eq_decide.mpr this

theorem link_sint_le : GoLink (.sint 64 "le") := by
  show GoLinkS 64 "le"
  simp only [GoLinkS, SBin, SRel]
  intro a b ha hb ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint_le_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  congr 1
  unfold goSLe
  have e1 : (Int64.ofInt a).toInt = a := by rw [Int64.toInt_ofInt, bmod_of_ok ha]
  have e2 : (Int64.ofInt b).toInt = b := by rw [Int64.toInt_ofInt, bmod_of_ok hb]
  have := @Int64.le_iff_toInt_le  (Int64.ofInt a) (Int64.ofInt b)
  rw [e1, e2] at this
  exact decide_eq_decide.mpr this

theorem sbmod8 (i : Int) (h1 : -2 ^ (8 - 1) ≤ i) (h2 : i < 2 ^ (8 - 1)) : i.bmod Int8.size = i := by
  show i.bmod 256 = i
  rw [Int.bmod_def]; omega

theorem sint8_to_int_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 8 "to_int") [.sint 8 i]) p s = .ok (.int i, s) := by rfl
theorem link_sint8_to_int : GoLink (.sint 8 "to_int") := by
  show GoLinkS 8 "to_int"
  simp only [GoLinkS, SToInt]
  intro i h1 h2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_to_int_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  refine ⟨?_, by rw [← h]; rfl⟩
  show -2 ^ 63 ≤ i ∧ i < 2 ^ 63
  omega

theorem sint8_to_nat_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 8 "to_nat") [.sint 8 i]) p s = .ok (.nat (Int8.ofInt i).toInt.toNat, s) := by rfl
theorem link_sint8_to_nat : GoLink (.sint 8 "to_nat") := by
  show GoLinkS 8 "to_nat"
  simp only [GoLinkS, SToNat]
  intro i h1 h2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_to_nat_run, Int8.toInt_ofInt, sbmod8 i h1 h2] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  unfold goSIntToNat
  by_cases hn : i < 0
  · rw [if_pos hn] at *
    refine ⟨by show (0:Nat) < 2 ^ 64; omega, ?_⟩
    rw [← h]; show Val.nat _ = Val.nat 0; congr 1; omega
  · rw [if_neg hn]
    refine ⟨by show i.toNat < 2 ^ 64; omega, ?_⟩
    rw [← h]; rfl

theorem sint8_of_nat_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Nat) :
    runM (evalPrimArms ap (.sint 8 "of_nat") [.nat a]) p s = .ok (.sint 8 (Int8.ofInt (Int.ofNat a)).toInt, s) := by rfl
theorem link_sint8_of_nat : GoLink (.sint 8 "of_nat") := by
  show GoLinkS 8 "of_nat"
  simp only [GoLinkS, SOfNat]
  intro a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_of_nat_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 8) ?_
  rw [Int8.toInt_ofInt]
  unfold wrapS
  rw [natLow64_eq ha]
  show (Int.ofNat a.val).bmod 256 = ((a.val % 2 ^ 64 : Nat) : Int).bmod (2 ^ 8)
  show (Int.ofNat a.val).bmod 256 = ((a.val % 2 ^ 64 : Nat) : Int).bmod 256
  rw [show Int.ofNat a.val = (a.val : Int) from rfl] <;> skip
  rw [Int.bmod_def, Int.bmod_def]
  omega

theorem sint8_of_int_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 8 "of_int") [.int i]) p s = .ok (.sint 8 (Int8.ofInt i).toInt, s) := by rfl
theorem link_sint8_of_int : GoLink (.sint 8 "of_int") := by
  show GoLinkS 8 "of_int"
  simp only [GoLinkS, SOfInt]
  intro a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_of_int_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 8) ?_
  rw [Int8.toInt_ofInt]
  unfold wrapS bigMod GoInt.view
  show a.val.bmod 256 = (a.val % 2 ^ 64).bmod 256
  rw [Int.bmod_def, Int.bmod_def]
  omega

theorem sbmod16 (i : Int) (h1 : -2 ^ (16 - 1) ≤ i) (h2 : i < 2 ^ (16 - 1)) : i.bmod Int16.size = i := by
  show i.bmod 65536 = i
  rw [Int.bmod_def]; omega

theorem sint16_to_int_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 16 "to_int") [.sint 16 i]) p s = .ok (.int i, s) := by rfl
theorem link_sint16_to_int : GoLink (.sint 16 "to_int") := by
  show GoLinkS 16 "to_int"
  simp only [GoLinkS, SToInt]
  intro i h1 h2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_to_int_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  refine ⟨?_, by rw [← h]; rfl⟩
  show -2 ^ 63 ≤ i ∧ i < 2 ^ 63
  omega

theorem sint16_to_nat_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 16 "to_nat") [.sint 16 i]) p s = .ok (.nat (Int16.ofInt i).toInt.toNat, s) := by rfl
theorem link_sint16_to_nat : GoLink (.sint 16 "to_nat") := by
  show GoLinkS 16 "to_nat"
  simp only [GoLinkS, SToNat]
  intro i h1 h2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_to_nat_run, Int16.toInt_ofInt, sbmod16 i h1 h2] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  unfold goSIntToNat
  by_cases hn : i < 0
  · rw [if_pos hn] at *
    refine ⟨by show (0:Nat) < 2 ^ 64; omega, ?_⟩
    rw [← h]; show Val.nat _ = Val.nat 0; congr 1; omega
  · rw [if_neg hn]
    refine ⟨by show i.toNat < 2 ^ 64; omega, ?_⟩
    rw [← h]; rfl

theorem sint16_of_nat_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Nat) :
    runM (evalPrimArms ap (.sint 16 "of_nat") [.nat a]) p s = .ok (.sint 16 (Int16.ofInt (Int.ofNat a)).toInt, s) := by rfl
theorem link_sint16_of_nat : GoLink (.sint 16 "of_nat") := by
  show GoLinkS 16 "of_nat"
  simp only [GoLinkS, SOfNat]
  intro a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_of_nat_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 16) ?_
  rw [Int16.toInt_ofInt]
  unfold wrapS
  rw [natLow64_eq ha]
  show (Int.ofNat a.val).bmod 65536 = ((a.val % 2 ^ 64 : Nat) : Int).bmod (2 ^ 16)
  show (Int.ofNat a.val).bmod 65536 = ((a.val % 2 ^ 64 : Nat) : Int).bmod 65536
  rw [show Int.ofNat a.val = (a.val : Int) from rfl] <;> skip
  rw [Int.bmod_def, Int.bmod_def]
  omega

theorem sint16_of_int_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 16 "of_int") [.int i]) p s = .ok (.sint 16 (Int16.ofInt i).toInt, s) := by rfl
theorem link_sint16_of_int : GoLink (.sint 16 "of_int") := by
  show GoLinkS 16 "of_int"
  simp only [GoLinkS, SOfInt]
  intro a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_of_int_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 16) ?_
  rw [Int16.toInt_ofInt]
  unfold wrapS bigMod GoInt.view
  show a.val.bmod 65536 = (a.val % 2 ^ 64).bmod 65536
  rw [Int.bmod_def, Int.bmod_def]
  omega

theorem sbmod32 (i : Int) (h1 : -2 ^ (32 - 1) ≤ i) (h2 : i < 2 ^ (32 - 1)) : i.bmod Int32.size = i := by
  show i.bmod 4294967296 = i
  rw [Int.bmod_def]; omega

theorem sint32_to_int_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 32 "to_int") [.sint 32 i]) p s = .ok (.int i, s) := by rfl
theorem link_sint32_to_int : GoLink (.sint 32 "to_int") := by
  show GoLinkS 32 "to_int"
  simp only [GoLinkS, SToInt]
  intro i h1 h2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_to_int_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  refine ⟨?_, by rw [← h]; rfl⟩
  show -2 ^ 63 ≤ i ∧ i < 2 ^ 63
  omega

theorem sint32_to_nat_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 32 "to_nat") [.sint 32 i]) p s = .ok (.nat (Int32.ofInt i).toInt.toNat, s) := by rfl
theorem link_sint32_to_nat : GoLink (.sint 32 "to_nat") := by
  show GoLinkS 32 "to_nat"
  simp only [GoLinkS, SToNat]
  intro i h1 h2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_to_nat_run, Int32.toInt_ofInt, sbmod32 i h1 h2] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  unfold goSIntToNat
  by_cases hn : i < 0
  · rw [if_pos hn] at *
    refine ⟨by show (0:Nat) < 2 ^ 64; omega, ?_⟩
    rw [← h]; show Val.nat _ = Val.nat 0; congr 1; omega
  · rw [if_neg hn]
    refine ⟨by show i.toNat < 2 ^ 64; omega, ?_⟩
    rw [← h]; rfl

theorem sint32_of_nat_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Nat) :
    runM (evalPrimArms ap (.sint 32 "of_nat") [.nat a]) p s = .ok (.sint 32 (Int32.ofInt (Int.ofNat a)).toInt, s) := by rfl
theorem link_sint32_of_nat : GoLink (.sint 32 "of_nat") := by
  show GoLinkS 32 "of_nat"
  simp only [GoLinkS, SOfNat]
  intro a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_of_nat_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 32) ?_
  rw [Int32.toInt_ofInt]
  unfold wrapS
  rw [natLow64_eq ha]
  show (Int.ofNat a.val).bmod 4294967296 = ((a.val % 2 ^ 64 : Nat) : Int).bmod (2 ^ 32)
  show (Int.ofNat a.val).bmod 4294967296 = ((a.val % 2 ^ 64 : Nat) : Int).bmod 4294967296
  rw [show Int.ofNat a.val = (a.val : Int) from rfl] <;> skip
  rw [Int.bmod_def, Int.bmod_def]
  omega

theorem sint32_of_int_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 32 "of_int") [.int i]) p s = .ok (.sint 32 (Int32.ofInt i).toInt, s) := by rfl
theorem link_sint32_of_int : GoLink (.sint 32 "of_int") := by
  show GoLinkS 32 "of_int"
  simp only [GoLinkS, SOfInt]
  intro a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_of_int_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 32) ?_
  rw [Int32.toInt_ofInt]
  unfold wrapS bigMod GoInt.view
  show a.val.bmod 4294967296 = (a.val % 2 ^ 64).bmod 4294967296
  rw [Int.bmod_def, Int.bmod_def]
  omega

theorem sbmod64 (i : Int) (h1 : -2 ^ (64 - 1) ≤ i) (h2 : i < 2 ^ (64 - 1)) : i.bmod Int64.size = i := by
  show i.bmod 18446744073709551616 = i
  rw [Int.bmod_def]; omega

theorem sint64_to_int_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 64 "to_int") [.sint 64 i]) p s = .ok (.int i, s) := by rfl
theorem link_sint64_to_int : GoLink (.sint 64 "to_int") := by
  show GoLinkS 64 "to_int"
  simp only [GoLinkS, SToInt]
  intro i h1 h2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint64_to_int_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  refine ⟨?_, by rw [← h]; rfl⟩
  show -2 ^ 63 ≤ i ∧ i < 2 ^ 63
  omega

theorem sint64_to_nat_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 64 "to_nat") [.sint 64 i]) p s = .ok (.nat (Int64.ofInt i).toInt.toNat, s) := by rfl
theorem link_sint64_to_nat : GoLink (.sint 64 "to_nat") := by
  show GoLinkS 64 "to_nat"
  simp only [GoLinkS, SToNat]
  intro i h1 h2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint64_to_nat_run, Int64.toInt_ofInt, sbmod64 i h1 h2] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  unfold goSIntToNat
  by_cases hn : i < 0
  · rw [if_pos hn] at *
    refine ⟨by show (0:Nat) < 2 ^ 64; omega, ?_⟩
    rw [← h]; show Val.nat _ = Val.nat 0; congr 1; omega
  · rw [if_neg hn]
    refine ⟨by show i.toNat < 2 ^ 64; omega, ?_⟩
    rw [← h]; rfl

theorem sint64_of_nat_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Nat) :
    runM (evalPrimArms ap (.sint 64 "of_nat") [.nat a]) p s = .ok (.sint 64 (Int64.ofInt (Int.ofNat a)).toInt, s) := by rfl
theorem link_sint64_of_nat : GoLink (.sint 64 "of_nat") := by
  show GoLinkS 64 "of_nat"
  simp only [GoLinkS, SOfNat]
  intro a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint64_of_nat_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 64) ?_
  rw [Int64.toInt_ofInt]
  unfold wrapS
  rw [natLow64_eq ha]
  show (Int.ofNat a.val).bmod 18446744073709551616 = ((a.val % 2 ^ 64 : Nat) : Int).bmod (2 ^ 64)
  show (Int.ofNat a.val).bmod 18446744073709551616 = ((a.val % 2 ^ 64 : Nat) : Int).bmod 18446744073709551616
  rw [show Int.ofNat a.val = (a.val : Int) from rfl] <;> skip
  rw [Int.bmod_def, Int.bmod_def]
  omega

theorem sint64_of_int_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 64 "of_int") [.int i]) p s = .ok (.sint 64 (Int64.ofInt i).toInt, s) := by rfl
theorem link_sint64_of_int : GoLink (.sint 64 "of_int") := by
  show GoLinkS 64 "of_int"
  simp only [GoLinkS, SOfInt]
  intro a ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint64_of_int_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 64) ?_
  rw [Int64.toInt_ofInt]
  unfold wrapS bigMod GoInt.view
  show a.val.bmod 18446744073709551616 = (a.val % 2 ^ 64).bmod 18446744073709551616
  rw [Int.bmod_def, Int.bmod_def]
  omega

theorem mapM_strOf (xs : List String) (p : Program) (s : EvalState) :
    runM ((xs.map Val.str).mapM strOf) p s = .ok (xs, s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mapM_cons]
    rw [runM_bind_ok _ _ p s x s rfl]
    show runM ((xs.map Val.str).mapM strOf >>= fun ys => pure (x :: ys)) p s = _
    rw [runM_bind_ok _ _ p s xs s ih]
    rfl

theorem string_intercalate_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState)
    (sep : String) (xs : List String) :
    runM (evalPrimArms ap .string_intercalate [.str sep, .list (xs.map Val.str)]) p s =
      .ok (.str (String.intercalate sep xs), s) := by
  unfold evalPrimArms; dsimp only
  show runM (((xs.map Val.str).mapM strOf) >>= fun parts => pure (Val.str (String.intercalate sep parts))) p s = _
  rw [runM_bind_ok _ _ p s xs s (mapM_strOf xs p s)]
  rfl

theorem link_string_intercalate : GoLink .string_intercalate := by
  intro sep xs ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [string_intercalate_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem link_string_to_utf8 : GoLink .string_to_utf8 := by
  intro a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap .string_to_utf8 [.str a]) p s =
      .ok (.array ((a.toUTF8.toList.map fun b => Val.uint 8 b.toNat)).toArray, s) := by rfl
  rw [e] at h
  have := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← this]
  show _ = Val.array _
  simp [goStrBytes, List.map_map, Function.comp_def]

theorem link_string_singleton : GoLink .string_singleton := by
  intro c ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap .string_singleton [.char c]) p s = .ok (.str (String.singleton c), s) := by rfl
  rw [e] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem sint8_add_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 8 "add") [.sint 8 a, .sint 8 b]) p s =
      .ok (.sint 8 ((Int8.ofInt a).add (Int8.ofInt b)).toInt, s) := by rfl
theorem link_sint8_add : GoLink (.sint 8 "add") := by
  show GoLinkS 8 "add"
  simp only [GoLinkS, SBinW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_add_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 8) ?_
  show (Int8.ofInt a + Int8.ofInt b).toInt = _
  rw [Int8.toInt_add, Int8.toInt_ofInt, Int8.toInt_ofInt, sbmod8 a ha1 ha2, sbmod8 b hb1 hb2]
  rfl

theorem sint8_sub_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 8 "sub") [.sint 8 a, .sint 8 b]) p s =
      .ok (.sint 8 ((Int8.ofInt a).sub (Int8.ofInt b)).toInt, s) := by rfl
theorem link_sint8_sub : GoLink (.sint 8 "sub") := by
  show GoLinkS 8 "sub"
  simp only [GoLinkS, SBinW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_sub_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 8) ?_
  show (Int8.ofInt a - Int8.ofInt b).toInt = _
  rw [Int8.toInt_sub, Int8.toInt_ofInt, Int8.toInt_ofInt, sbmod8 a ha1 ha2, sbmod8 b hb1 hb2]
  rfl

theorem sint8_mul_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 8 "mul") [.sint 8 a, .sint 8 b]) p s =
      .ok (.sint 8 ((Int8.ofInt a).mul (Int8.ofInt b)).toInt, s) := by rfl
theorem link_sint8_mul : GoLink (.sint 8 "mul") := by
  show GoLinkS 8 "mul"
  simp only [GoLinkS, SBinW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_mul_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 8) ?_
  show (Int8.ofInt a * Int8.ofInt b).toInt = _
  rw [Int8.toInt_mul, Int8.toInt_ofInt, Int8.toInt_ofInt, sbmod8 a ha1 ha2, sbmod8 b hb1 hb2]
  rfl

theorem sint8_div_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 8 "div") [.sint 8 a, .sint 8 b]) p s =
      .ok (.sint 8 ((Int8.ofInt a).div (Int8.ofInt b)).toInt, s) := by rfl
theorem link_sint8_div : GoLink (.sint 8 "div") := by
  show GoLinkS 8 "div"
  simp only [GoLinkS, SBinW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_div_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 8) ?_
  show (Int8.ofInt a / Int8.ofInt b).toInt = _
  rw [Int8.toInt_div, Int8.toInt_ofInt, Int8.toInt_ofInt, sbmod8 a ha1 ha2, sbmod8 b hb1 hb2]
  unfold goSDivW wrapS goQuo
  by_cases hb : b = 0
  · subst hb; simp
  · rw [if_neg hb]

theorem sint8_mod_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 8 "mod") [.sint 8 a, .sint 8 b]) p s =
      .ok (.sint 8 ((Int8.ofInt a).mod (Int8.ofInt b)).toInt, s) := by rfl
theorem link_sint8_mod : GoLink (.sint 8 "mod") := by
  show GoLinkS 8 "mod"
  simp only [GoLinkS, SBinW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_mod_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 8) ?_
  show (Int8.ofInt a % Int8.ofInt b).toInt = _
  rw [Int8.toInt_mod, Int8.toInt_ofInt, Int8.toInt_ofInt, sbmod8 a ha1 ha2, sbmod8 b hb1 hb2]
  unfold sMod goRem
  by_cases hb : b = 0
  · subst hb; simp
  · rw [if_neg hb]

theorem sint8_eq_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 8 "eq") [.sint 8 a, .sint 8 b]) p s =
      .ok (.bool (decide (a = b)), s) := by rfl
theorem link_sint8_eq : GoLink (.sint 8 "eq") := by
  show GoLinkS 8 "eq"
  simp only [GoLinkS, SRelW]
  intro a b _ _ _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_eq_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem sint8_lt_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 8 "lt") [.sint 8 a, .sint 8 b]) p s =
      .ok (.bool (decide (Int8.ofInt a < Int8.ofInt b)), s) := by rfl
theorem link_sint8_lt : GoLink (.sint 8 "lt") := by
  show GoLinkS 8 "lt"
  simp only [GoLinkS, SRelW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_lt_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg Val.bool ?_
  unfold goSLt
  have e1 : (Int8.ofInt a).toInt = a := by rw [Int8.toInt_ofInt, sbmod8 a ha1 ha2]
  have e2 : (Int8.ofInt b).toInt = b := by rw [Int8.toInt_ofInt, sbmod8 b hb1 hb2]
  have := @Int8.lt_iff_toInt_lt (Int8.ofInt a) (Int8.ofInt b)
  rw [e1, e2] at this
  exact decide_eq_decide.mpr this

theorem sint8_le_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 8 "le") [.sint 8 a, .sint 8 b]) p s =
      .ok (.bool (decide (Int8.ofInt a ≤ Int8.ofInt b)), s) := by rfl
theorem link_sint8_le : GoLink (.sint 8 "le") := by
  show GoLinkS 8 "le"
  simp only [GoLinkS, SRelW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_le_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg Val.bool ?_
  unfold goSLe
  have e1 : (Int8.ofInt a).toInt = a := by rw [Int8.toInt_ofInt, sbmod8 a ha1 ha2]
  have e2 : (Int8.ofInt b).toInt = b := by rw [Int8.toInt_ofInt, sbmod8 b hb1 hb2]
  have := @Int8.le_iff_toInt_le (Int8.ofInt a) (Int8.ofInt b)
  rw [e1, e2] at this
  exact decide_eq_decide.mpr this

theorem sint16_add_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 16 "add") [.sint 16 a, .sint 16 b]) p s =
      .ok (.sint 16 ((Int16.ofInt a).add (Int16.ofInt b)).toInt, s) := by rfl
theorem link_sint16_add : GoLink (.sint 16 "add") := by
  show GoLinkS 16 "add"
  simp only [GoLinkS, SBinW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_add_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 16) ?_
  show (Int16.ofInt a + Int16.ofInt b).toInt = _
  rw [Int16.toInt_add, Int16.toInt_ofInt, Int16.toInt_ofInt, sbmod16 a ha1 ha2, sbmod16 b hb1 hb2]
  rfl

theorem sint16_sub_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 16 "sub") [.sint 16 a, .sint 16 b]) p s =
      .ok (.sint 16 ((Int16.ofInt a).sub (Int16.ofInt b)).toInt, s) := by rfl
theorem link_sint16_sub : GoLink (.sint 16 "sub") := by
  show GoLinkS 16 "sub"
  simp only [GoLinkS, SBinW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_sub_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 16) ?_
  show (Int16.ofInt a - Int16.ofInt b).toInt = _
  rw [Int16.toInt_sub, Int16.toInt_ofInt, Int16.toInt_ofInt, sbmod16 a ha1 ha2, sbmod16 b hb1 hb2]
  rfl

theorem sint16_mul_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 16 "mul") [.sint 16 a, .sint 16 b]) p s =
      .ok (.sint 16 ((Int16.ofInt a).mul (Int16.ofInt b)).toInt, s) := by rfl
theorem link_sint16_mul : GoLink (.sint 16 "mul") := by
  show GoLinkS 16 "mul"
  simp only [GoLinkS, SBinW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_mul_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 16) ?_
  show (Int16.ofInt a * Int16.ofInt b).toInt = _
  rw [Int16.toInt_mul, Int16.toInt_ofInt, Int16.toInt_ofInt, sbmod16 a ha1 ha2, sbmod16 b hb1 hb2]
  rfl

theorem sint16_div_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 16 "div") [.sint 16 a, .sint 16 b]) p s =
      .ok (.sint 16 ((Int16.ofInt a).div (Int16.ofInt b)).toInt, s) := by rfl
theorem link_sint16_div : GoLink (.sint 16 "div") := by
  show GoLinkS 16 "div"
  simp only [GoLinkS, SBinW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_div_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 16) ?_
  show (Int16.ofInt a / Int16.ofInt b).toInt = _
  rw [Int16.toInt_div, Int16.toInt_ofInt, Int16.toInt_ofInt, sbmod16 a ha1 ha2, sbmod16 b hb1 hb2]
  unfold goSDivW wrapS goQuo
  by_cases hb : b = 0
  · subst hb; simp
  · rw [if_neg hb]

theorem sint16_mod_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 16 "mod") [.sint 16 a, .sint 16 b]) p s =
      .ok (.sint 16 ((Int16.ofInt a).mod (Int16.ofInt b)).toInt, s) := by rfl
theorem link_sint16_mod : GoLink (.sint 16 "mod") := by
  show GoLinkS 16 "mod"
  simp only [GoLinkS, SBinW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_mod_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 16) ?_
  show (Int16.ofInt a % Int16.ofInt b).toInt = _
  rw [Int16.toInt_mod, Int16.toInt_ofInt, Int16.toInt_ofInt, sbmod16 a ha1 ha2, sbmod16 b hb1 hb2]
  unfold sMod goRem
  by_cases hb : b = 0
  · subst hb; simp
  · rw [if_neg hb]

theorem sint16_eq_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 16 "eq") [.sint 16 a, .sint 16 b]) p s =
      .ok (.bool (decide (a = b)), s) := by rfl
theorem link_sint16_eq : GoLink (.sint 16 "eq") := by
  show GoLinkS 16 "eq"
  simp only [GoLinkS, SRelW]
  intro a b _ _ _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_eq_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem sint16_lt_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 16 "lt") [.sint 16 a, .sint 16 b]) p s =
      .ok (.bool (decide (Int16.ofInt a < Int16.ofInt b)), s) := by rfl
theorem link_sint16_lt : GoLink (.sint 16 "lt") := by
  show GoLinkS 16 "lt"
  simp only [GoLinkS, SRelW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_lt_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg Val.bool ?_
  unfold goSLt
  have e1 : (Int16.ofInt a).toInt = a := by rw [Int16.toInt_ofInt, sbmod16 a ha1 ha2]
  have e2 : (Int16.ofInt b).toInt = b := by rw [Int16.toInt_ofInt, sbmod16 b hb1 hb2]
  have := @Int16.lt_iff_toInt_lt (Int16.ofInt a) (Int16.ofInt b)
  rw [e1, e2] at this
  exact decide_eq_decide.mpr this

theorem sint16_le_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 16 "le") [.sint 16 a, .sint 16 b]) p s =
      .ok (.bool (decide (Int16.ofInt a ≤ Int16.ofInt b)), s) := by rfl
theorem link_sint16_le : GoLink (.sint 16 "le") := by
  show GoLinkS 16 "le"
  simp only [GoLinkS, SRelW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_le_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg Val.bool ?_
  unfold goSLe
  have e1 : (Int16.ofInt a).toInt = a := by rw [Int16.toInt_ofInt, sbmod16 a ha1 ha2]
  have e2 : (Int16.ofInt b).toInt = b := by rw [Int16.toInt_ofInt, sbmod16 b hb1 hb2]
  have := @Int16.le_iff_toInt_le (Int16.ofInt a) (Int16.ofInt b)
  rw [e1, e2] at this
  exact decide_eq_decide.mpr this

theorem sint32_add_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 32 "add") [.sint 32 a, .sint 32 b]) p s =
      .ok (.sint 32 ((Int32.ofInt a).add (Int32.ofInt b)).toInt, s) := by rfl
theorem link_sint32_add : GoLink (.sint 32 "add") := by
  show GoLinkS 32 "add"
  simp only [GoLinkS, SBinW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_add_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 32) ?_
  show (Int32.ofInt a + Int32.ofInt b).toInt = _
  rw [Int32.toInt_add, Int32.toInt_ofInt, Int32.toInt_ofInt, sbmod32 a ha1 ha2, sbmod32 b hb1 hb2]
  rfl

theorem sint32_sub_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 32 "sub") [.sint 32 a, .sint 32 b]) p s =
      .ok (.sint 32 ((Int32.ofInt a).sub (Int32.ofInt b)).toInt, s) := by rfl
theorem link_sint32_sub : GoLink (.sint 32 "sub") := by
  show GoLinkS 32 "sub"
  simp only [GoLinkS, SBinW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_sub_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 32) ?_
  show (Int32.ofInt a - Int32.ofInt b).toInt = _
  rw [Int32.toInt_sub, Int32.toInt_ofInt, Int32.toInt_ofInt, sbmod32 a ha1 ha2, sbmod32 b hb1 hb2]
  rfl

theorem sint32_mul_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 32 "mul") [.sint 32 a, .sint 32 b]) p s =
      .ok (.sint 32 ((Int32.ofInt a).mul (Int32.ofInt b)).toInt, s) := by rfl
theorem link_sint32_mul : GoLink (.sint 32 "mul") := by
  show GoLinkS 32 "mul"
  simp only [GoLinkS, SBinW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_mul_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 32) ?_
  show (Int32.ofInt a * Int32.ofInt b).toInt = _
  rw [Int32.toInt_mul, Int32.toInt_ofInt, Int32.toInt_ofInt, sbmod32 a ha1 ha2, sbmod32 b hb1 hb2]
  rfl

theorem sint32_div_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 32 "div") [.sint 32 a, .sint 32 b]) p s =
      .ok (.sint 32 ((Int32.ofInt a).div (Int32.ofInt b)).toInt, s) := by rfl
theorem link_sint32_div : GoLink (.sint 32 "div") := by
  show GoLinkS 32 "div"
  simp only [GoLinkS, SBinW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_div_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 32) ?_
  show (Int32.ofInt a / Int32.ofInt b).toInt = _
  rw [Int32.toInt_div, Int32.toInt_ofInt, Int32.toInt_ofInt, sbmod32 a ha1 ha2, sbmod32 b hb1 hb2]
  unfold goSDivW wrapS goQuo
  by_cases hb : b = 0
  · subst hb; simp
  · rw [if_neg hb]

theorem sint32_mod_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 32 "mod") [.sint 32 a, .sint 32 b]) p s =
      .ok (.sint 32 ((Int32.ofInt a).mod (Int32.ofInt b)).toInt, s) := by rfl
theorem link_sint32_mod : GoLink (.sint 32 "mod") := by
  show GoLinkS 32 "mod"
  simp only [GoLinkS, SBinW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_mod_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 32) ?_
  show (Int32.ofInt a % Int32.ofInt b).toInt = _
  rw [Int32.toInt_mod, Int32.toInt_ofInt, Int32.toInt_ofInt, sbmod32 a ha1 ha2, sbmod32 b hb1 hb2]
  unfold sMod goRem
  by_cases hb : b = 0
  · subst hb; simp
  · rw [if_neg hb]

theorem sint32_eq_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 32 "eq") [.sint 32 a, .sint 32 b]) p s =
      .ok (.bool (decide (a = b)), s) := by rfl
theorem link_sint32_eq : GoLink (.sint 32 "eq") := by
  show GoLinkS 32 "eq"
  simp only [GoLinkS, SRelW]
  intro a b _ _ _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_eq_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem sint32_lt_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 32 "lt") [.sint 32 a, .sint 32 b]) p s =
      .ok (.bool (decide (Int32.ofInt a < Int32.ofInt b)), s) := by rfl
theorem link_sint32_lt : GoLink (.sint 32 "lt") := by
  show GoLinkS 32 "lt"
  simp only [GoLinkS, SRelW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_lt_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg Val.bool ?_
  unfold goSLt
  have e1 : (Int32.ofInt a).toInt = a := by rw [Int32.toInt_ofInt, sbmod32 a ha1 ha2]
  have e2 : (Int32.ofInt b).toInt = b := by rw [Int32.toInt_ofInt, sbmod32 b hb1 hb2]
  have := @Int32.lt_iff_toInt_lt (Int32.ofInt a) (Int32.ofInt b)
  rw [e1, e2] at this
  exact decide_eq_decide.mpr this

theorem sint32_le_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Int) :
    runM (evalPrimArms ap (.sint 32 "le") [.sint 32 a, .sint 32 b]) p s =
      .ok (.bool (decide (Int32.ofInt a ≤ Int32.ofInt b)), s) := by rfl
theorem link_sint32_le : GoLink (.sint 32 "le") := by
  show GoLinkS 32 "le"
  simp only [GoLinkS, SRelW]
  intro a b ha1 ha2 hb1 hb2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_le_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg Val.bool ?_
  unfold goSLe
  have e1 : (Int32.ofInt a).toInt = a := by rw [Int32.toInt_ofInt, sbmod32 a ha1 ha2]
  have e2 : (Int32.ofInt b).toInt = b := by rw [Int32.toInt_ofInt, sbmod32 b hb1 hb2]
  have := @Int32.le_iff_toInt_le (Int32.ofInt a) (Int32.ofInt b)
  rw [e1, e2] at this
  exact decide_eq_decide.mpr this

theorem sint8_neg_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 8 "neg") [.sint 8 i]) p s = .ok (.sint 8 ((Int8.ofInt i).neg).toInt, s) := by rfl
theorem link_sint8_neg : GoLink (.sint 8 "neg") := by
  show GoLinkS 8 "neg"
  simp only [GoLinkS, SUnW]
  intro a h1 h2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_neg_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 8) ?_
  show (-Int8.ofInt a).toInt = _
  rw [Int8.toInt_neg, Int8.toInt_ofInt, sbmod8 a h1 h2]
  unfold goSNegW wrapS
  rfl

theorem sint8_not_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 8 "not") [.sint 8 i]) p s = .ok (.sint 8 ((Int8.ofInt i).complement).toInt, s) := by rfl
theorem link_sint8_not : GoLink (.sint 8 "not") := by
  show GoLinkS 8 "not"
  simp only [GoLinkS, SUnW]
  intro a h1 h2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_not_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 8) ?_
  show (~~~Int8.ofInt a).toInt = _
  rw [Int8.toInt_not, Int8.toInt_ofInt, sbmod8 a h1 h2]
  unfold goSNotW wrapS
  rfl

theorem sint8_to_uint_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 8 "to_uint") [.sint 8 i]) p s =
      .ok (.uint 8 (UInt8.ofNat ((Int8.ofInt i).toUInt8.toNat)).toNat, s) := by rfl
theorem link_sint8_to_uint : GoLink (.sint 8 "to_uint") := by
  show GoLinkS 8 "to_uint"
  simp only [GoLinkS, SToUint]
  intro a _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_to_uint_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.uint 8) ?_
  rw [UInt8.toNat_ofNat']
  have e : (Int8.ofInt a).toUInt8.toNat = (a % 2 ^ 8).toNat := by
    show (Int8.ofInt a).toUInt8.toBitVec.toNat = _
    rw [Int8.toBitVec_toUInt8]
    show (BitVec.ofInt 8 a).toNat = _
    rw [BitVec.toNat_ofInt]; rfl
  rw [e]
  unfold goSToUint
  omega

theorem sint16_neg_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 16 "neg") [.sint 16 i]) p s = .ok (.sint 16 ((Int16.ofInt i).neg).toInt, s) := by rfl
theorem link_sint16_neg : GoLink (.sint 16 "neg") := by
  show GoLinkS 16 "neg"
  simp only [GoLinkS, SUnW]
  intro a h1 h2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_neg_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 16) ?_
  show (-Int16.ofInt a).toInt = _
  rw [Int16.toInt_neg, Int16.toInt_ofInt, sbmod16 a h1 h2]
  unfold goSNegW wrapS
  rfl

theorem sint16_not_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 16 "not") [.sint 16 i]) p s = .ok (.sint 16 ((Int16.ofInt i).complement).toInt, s) := by rfl
theorem link_sint16_not : GoLink (.sint 16 "not") := by
  show GoLinkS 16 "not"
  simp only [GoLinkS, SUnW]
  intro a h1 h2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_not_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 16) ?_
  show (~~~Int16.ofInt a).toInt = _
  rw [Int16.toInt_not, Int16.toInt_ofInt, sbmod16 a h1 h2]
  unfold goSNotW wrapS
  rfl

theorem sint16_to_uint_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 16 "to_uint") [.sint 16 i]) p s =
      .ok (.uint 16 (UInt16.ofNat ((Int16.ofInt i).toUInt16.toNat)).toNat, s) := by rfl
theorem link_sint16_to_uint : GoLink (.sint 16 "to_uint") := by
  show GoLinkS 16 "to_uint"
  simp only [GoLinkS, SToUint]
  intro a _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_to_uint_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.uint 16) ?_
  rw [UInt16.toNat_ofNat']
  have e : (Int16.ofInt a).toUInt16.toNat = (a % 2 ^ 16).toNat := by
    show (Int16.ofInt a).toUInt16.toBitVec.toNat = _
    rw [Int16.toBitVec_toUInt16]
    show (BitVec.ofInt 16 a).toNat = _
    rw [BitVec.toNat_ofInt]; rfl
  rw [e]
  unfold goSToUint
  omega

theorem sint32_neg_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 32 "neg") [.sint 32 i]) p s = .ok (.sint 32 ((Int32.ofInt i).neg).toInt, s) := by rfl
theorem link_sint32_neg : GoLink (.sint 32 "neg") := by
  show GoLinkS 32 "neg"
  simp only [GoLinkS, SUnW]
  intro a h1 h2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_neg_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 32) ?_
  show (-Int32.ofInt a).toInt = _
  rw [Int32.toInt_neg, Int32.toInt_ofInt, sbmod32 a h1 h2]
  unfold goSNegW wrapS
  rfl

theorem sint32_not_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 32 "not") [.sint 32 i]) p s = .ok (.sint 32 ((Int32.ofInt i).complement).toInt, s) := by rfl
theorem link_sint32_not : GoLink (.sint 32 "not") := by
  show GoLinkS 32 "not"
  simp only [GoLinkS, SUnW]
  intro a h1 h2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_not_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 32) ?_
  show (~~~Int32.ofInt a).toInt = _
  rw [Int32.toInt_not, Int32.toInt_ofInt, sbmod32 a h1 h2]
  unfold goSNotW wrapS
  rfl

theorem sint32_to_uint_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 32 "to_uint") [.sint 32 i]) p s =
      .ok (.uint 32 (UInt32.ofNat ((Int32.ofInt i).toUInt32.toNat)).toNat, s) := by rfl
theorem link_sint32_to_uint : GoLink (.sint 32 "to_uint") := by
  show GoLinkS 32 "to_uint"
  simp only [GoLinkS, SToUint]
  intro a _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_to_uint_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.uint 32) ?_
  rw [UInt32.toNat_ofNat']
  have e : (Int32.ofInt a).toUInt32.toNat = (a % 2 ^ 32).toNat := by
    show (Int32.ofInt a).toUInt32.toBitVec.toNat = _
    rw [Int32.toBitVec_toUInt32]
    show (BitVec.ofInt 32 a).toNat = _
    rw [BitVec.toNat_ofInt]; rfl
  rw [e]
  unfold goSToUint
  omega

theorem sint64_neg_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 64 "neg") [.sint 64 i]) p s = .ok (.sint 64 ((Int64.ofInt i).neg).toInt, s) := by rfl
theorem link_sint64_neg : GoLink (.sint 64 "neg") := by
  show GoLinkS 64 "neg"
  simp only [GoLinkS, SUnW]
  intro a h1 h2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint64_neg_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 64) ?_
  show (-Int64.ofInt a).toInt = _
  rw [Int64.toInt_neg, Int64.toInt_ofInt, sbmod64 a h1 h2]
  unfold goSNegW wrapS
  rfl

theorem sint64_not_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 64 "not") [.sint 64 i]) p s = .ok (.sint 64 ((Int64.ofInt i).complement).toInt, s) := by rfl
theorem link_sint64_not : GoLink (.sint 64 "not") := by
  show GoLinkS 64 "not"
  simp only [GoLinkS, SUnW]
  intro a h1 h2 ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint64_not_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 64) ?_
  show (~~~Int64.ofInt a).toInt = _
  rw [Int64.toInt_not, Int64.toInt_ofInt, sbmod64 a h1 h2]
  unfold goSNotW wrapS
  rfl

theorem sint64_to_uint_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 64 "to_uint") [.sint 64 i]) p s =
      .ok (.uint 64 (UInt64.ofNat ((Int64.ofInt i).toUInt64.toNat)).toNat, s) := by rfl
theorem link_sint64_to_uint : GoLink (.sint 64 "to_uint") := by
  show GoLinkS 64 "to_uint"
  simp only [GoLinkS, SToUint]
  intro a _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint64_to_uint_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.uint 64) ?_
  rw [UInt64.toNat_ofNat']
  have e : (Int64.ofInt a).toUInt64.toNat = (a % 2 ^ 64).toNat := by
    show (Int64.ofInt a).toUInt64.toBitVec.toNat = _
    rw [Int64.toBitVec_toUInt64]
    show (BitVec.ofInt 64 a).toNat = _
    rw [BitVec.toNat_ofInt]; rfl
  rw [e]
  unfold goSToUint
  omega

theorem mapM_opt {ap : Val → List Val → EvalM Val} {p : Program} {f : Val} {g : Val → Option Val} :
    ∀ (xs : List Val) (s : EvalState) (rs : List (Option Val)) (s' : EvalState),
      Denotes1 ap p f xs (fun x => .opt (g x)) →
      runM (xs.mapM fun x => do optOf (← ap f [x])) p s = .ok (rs, s') → rs = xs.map g := by
  intro xs
  induction xs with
  | nil =>
    intro s rs s' _ h
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    rfl
  | cons x xs ih =>
    intro s rs s' hd h
    simp only [List.mapM_cons] at h
    obtain ⟨y, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨ys, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, -⟩ := runM_pure_ok' h4
    obtain ⟨w, s0, h5, h6⟩ := runM_bind_inv _ _ _ _ _ _ h1
    obtain ⟨hy, -⟩ := optOf_ok' h6
    have hw := hd x List.mem_cons_self s s0 w h5
    have hys := ih s1 ys s2 (fun z hz => hd z (List.mem_cons_of_mem _ hz)) h3
    rw [hys]
    have : Val.opt y = Val.opt (g x) := by rw [← hy, ← hw]
    cases this
    rfl

theorem link_list_filter_map : GoLink .list_filter_map := by
  intro f xs g ap p s s' v hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨rs, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  have := mapM_opt xs s rs s2 hd h3
  rw [this, goFilterMap_eq]
  show Val.list _ = Val.list _
  congr 1
  rw [List.filterMap_map]
  simp [Function.comp_def]

theorem link_array_set : GoLink .array_set := by
  intro xs i x hl ap p s s' v hi h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨arr, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨rfl, hs⟩ := runM_pure_ok' (show runM (pure xs.toArray : EvalM (Array Val)) p s = .ok (arr, s1) from h1)
  subst hs
  obtain ⟨k, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨hk, hs2⟩ := natOf_ok h3
  cases hk; subst hs2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  rw [goSetA_eq xs hi hl]
  show Val.array _ = Val.array _
  congr 1
  by_cases hlt : i.val < xs.length
  · simp [hlt, Array.set!, Array.setIfInBounds]
  · simp [hlt]

theorem link_array_modify : GoLink .array_modify := by
  intro xs i f g hl ap p s s' v hi hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨arr, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨rfl, hs⟩ := runM_pure_ok' (show runM (pure xs.toArray : EvalM (Array Val)) p s = .ok (arr, s1) from h1)
  subst hs
  obtain ⟨k, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨hk, hs2⟩ := natOf_ok h3
  cases hk; subst hs2
  rw [goModify_eq xs hi hl]
  by_cases hlt : i.val < xs.length
  · have hsz : i.val < xs.toArray.size := by simpa using hlt
    rw [dif_pos hsz] at h4
    obtain ⟨y, s3, h5, h6⟩ := runM_bind_inv _ _ _ _ _ _ h4
    obtain ⟨rfl, -⟩ := runM_pure_ok' h6
    have hy := hd xs[i.val] (List.getElem_mem hlt) _ _ y h5
    simp [hlt, ← hy, Array.set!, Array.setIfInBounds]
  · have hsz : ¬ i.val < xs.toArray.size := by simpa using hlt
    rw [dif_neg hsz] at h4
    obtain ⟨rfl, -⟩ := runM_pure_ok' h4
    simp [hlt]

theorem arms_nat_land {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v a b : Val}
    (h : runM (evalPrimArms ap .nat_land [a, b]) p s = .ok (v, s')) :
    ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (x &&& y) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hy
  exact ⟨x, y, rfl, rfl, rfl, rfl⟩

theorem link_nat_land : GoLink .nat_land := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_land (fun ha hb => natAnd_correct _ _ ha hb) ha hb h

theorem arms_nat_lor {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v a b : Val}
    (h : runM (evalPrimArms ap .nat_lor [a, b]) p s = .ok (v, s')) :
    ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (x ||| y) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hy
  exact ⟨x, y, rfl, rfl, rfl, rfl⟩

theorem link_nat_lor : GoLink .nat_lor := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_lor (fun ha hb => natOr_correct _ _ ha hb) ha hb h

theorem arms_nat_xor {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v a b : Val}
    (h : runM (evalPrimArms ap .nat_xor [a, b]) p s = .ok (v, s')) :
    ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (x ^^^ y) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hy
  exact ⟨x, y, rfl, rfl, rfl, rfl⟩

theorem link_nat_xor : GoLink .nat_xor := fun _ _ ha hb _ _ _ _ _ h =>
  nat_bin arms_nat_xor (fun ha hb => natXor_correct _ _ ha hb) ha hb h

theorem fden_canon {r : Float} (hn : goCanonNaN.isNaN = true) : FDen (goFloatCanon r) r := by
  unfold goFloatCanon
  by_cases h : r.isNaN = true
  · rw [if_pos h]; exact Or.inr ⟨hn, h⟩
  · rw [if_neg h]; exact Or.inl rfl

theorem float_add_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Float) :
    runM (evalPrimArms ap (.float .add) [.float a, .float b]) p s = .ok (.float (a + b), s) := by rfl

theorem link_float_add : GoLink (.float .add) := by
  show GoLinkF .add
  simp only [GoLinkF, FBin]
  intro hn a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_add_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold goFloatAdd; exact fden_canon hn⟩

theorem float_sub_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Float) :
    runM (evalPrimArms ap (.float .sub) [.float a, .float b]) p s = .ok (.float (a - b), s) := by rfl

theorem link_float_sub : GoLink (.float .sub) := by
  show GoLinkF .sub
  simp only [GoLinkF, FBin]
  intro hn a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_sub_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold goFloatSub; exact fden_canon hn⟩

theorem float_mul_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Float) :
    runM (evalPrimArms ap (.float .mul) [.float a, .float b]) p s = .ok (.float (a * b), s) := by rfl

theorem link_float_mul : GoLink (.float .mul) := by
  show GoLinkF .mul
  simp only [GoLinkF, FBin]
  intro hn a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_mul_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold goFloatMul; exact fden_canon hn⟩

theorem float_div_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Float) :
    runM (evalPrimArms ap (.float .div) [.float a, .float b]) p s = .ok (.float (a / b), s) := by rfl

theorem link_float_div : GoLink (.float .div) := by
  show GoLinkF .div
  simp only [GoLinkF, FBin]
  intro hn a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_div_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold goFloatDiv; exact fden_canon hn⟩

theorem float_abs_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Float) :
    runM (evalPrimArms ap (.float .abs) [.float a]) p s = .ok (.float (Float.abs a), s) := by rfl

theorem link_float_abs : GoLink (.float .abs) := by
  show GoLinkF .abs
  simp only [GoLinkF, FUn]
  intro hn a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_abs_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold goFloatAbs; exact fden_canon hn⟩

theorem float_sqrt_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Float) :
    runM (evalPrimArms ap (.float .sqrt) [.float a]) p s = .ok (.float (Float.sqrt a), s) := by rfl

theorem link_float_sqrt : GoLink (.float .sqrt) := by
  show GoLinkF .sqrt
  simp only [GoLinkF, FUn]
  intro hn a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_sqrt_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold goFloatSqrt; exact fden_canon hn⟩

theorem float_floor_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Float) :
    runM (evalPrimArms ap (.float .floor) [.float a]) p s = .ok (.float (Float.floor a), s) := by rfl

theorem link_float_floor : GoLink (.float .floor) := by
  show GoLinkF .floor
  simp only [GoLinkF, FUn]
  intro hn a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_floor_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold goFloatFloor; exact fden_canon hn⟩

theorem float_ceil_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Float) :
    runM (evalPrimArms ap (.float .ceil) [.float a]) p s = .ok (.float (Float.ceil a), s) := by rfl

theorem link_float_ceil : GoLink (.float .ceil) := by
  show GoLinkF .ceil
  simp only [GoLinkF, FUn]
  intro hn a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_ceil_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold goFloatCeil; exact fden_canon hn⟩

theorem float_neg_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Float) :
    runM (evalPrimArms ap (.float .neg) [.float a]) p s = .ok (.float (Float.neg a), s) := by rfl

theorem link_float_neg : GoLink (.float .neg) := by
  show GoLinkF .neg
  simp only [GoLinkF, FUn]
  intro hneg hn a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_neg_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  refine ⟨_, h.symm, ?_⟩
  unfold goFloatNeg
  by_cases hx : a.isNaN = true
  · rw [if_pos hx]; exact Or.inr ⟨hn, hneg a hx⟩
  · rw [if_neg hx]; exact Or.inl rfl

theorem float_eq_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Float) :
    runM (evalPrimArms ap (.float .eq) [.float a, .float b]) p s = .ok (.bool (Float.beq a b), s) := by rfl

theorem link_float_eq : GoLink (.float .eq) := by
  show GoLinkF .eq
  simp only [GoLinkF, FRel]
  intro a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_eq_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem float_lt_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Float) :
    runM (evalPrimArms ap (.float .lt) [.float a, .float b]) p s = .ok (.bool (decide (a < b)), s) := by rfl

theorem link_float_lt : GoLink (.float .lt) := by
  show GoLinkF .lt
  simp only [GoLinkF, FRel]
  intro a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_lt_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem float_le_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a b : Float) :
    runM (evalPrimArms ap (.float .le) [.float a, .float b]) p s = .ok (.bool (decide (a ≤ b)), s) := by rfl

theorem link_float_le : GoLink (.float .le) := by
  show GoLinkF .le
  simp only [GoLinkF, FRel]
  intro a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_le_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem float_is_nan_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Float) :
    runM (evalPrimArms ap (.float .is_nan) [.float a]) p s = .ok (.bool (a.isNaN), s) := by rfl

theorem link_float_is_nan : GoLink (.float .is_nan) := by
  show GoLinkF .is_nan
  simp only [GoLinkF, FPred]
  intro a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_is_nan_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem float_is_inf_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Float) :
    runM (evalPrimArms ap (.float .is_inf) [.float a]) p s = .ok (.bool (a.isInf), s) := by rfl

theorem link_float_is_inf : GoLink (.float .is_inf) := by
  show GoLinkF .is_inf
  simp only [GoLinkF, FPred]
  intro a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_is_inf_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem float_to_bits_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (a : Float) :
    runM (evalPrimArms ap (.float .to_bits) [.float a]) p s = .ok (.uint 64 (Float.toBits a).toNat, s) := by rfl
theorem link_float_to_bits : GoLink (.float .to_bits) := by
  show GoLinkF .to_bits
  simp only [GoLinkF]
  intro a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_to_bits_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem float_of_bits_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (n : Nat) :
    runM (evalPrimArms ap (.float .of_bits) [.uint 64 n]) p s = .ok (.float (Float.ofBits (UInt64.ofNat n)), s) := by rfl
theorem link_float_of_bits : GoLink (.float .of_bits) := by
  show GoLinkF .of_bits
  simp only [GoLinkF]
  intro hn n ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_of_bits_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  exact ⟨_, h.symm, by unfold goFloatOfBits; exact fden_canon hn⟩

theorem float_from_uint8_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (n : Nat) :
    runM (evalPrimArms ap (.float .from_uint8) [.uint 8 n]) p s = .ok (.float (goUToFloat 8 n), s) := by rfl
theorem link_float_from_uint8 : GoLink (.float .from_uint8) := by
  show GoLinkF .from_uint8
  simp only [GoLinkF, FromU]
  intro n ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_from_uint8_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem float_from_int8_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.float .from_int8) [.sint 8 i]) p s = .ok (.float (goSToFloat 8 i), s) := by rfl
theorem link_float_from_int8 : GoLink (.float .from_int8) := by
  show GoLinkF .from_int8
  simp only [GoLinkF, FromS]
  intro i ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_from_int8_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem float_from_uint16_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (n : Nat) :
    runM (evalPrimArms ap (.float .from_uint16) [.uint 16 n]) p s = .ok (.float (goUToFloat 16 n), s) := by rfl
theorem link_float_from_uint16 : GoLink (.float .from_uint16) := by
  show GoLinkF .from_uint16
  simp only [GoLinkF, FromU]
  intro n ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_from_uint16_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem float_from_int16_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.float .from_int16) [.sint 16 i]) p s = .ok (.float (goSToFloat 16 i), s) := by rfl
theorem link_float_from_int16 : GoLink (.float .from_int16) := by
  show GoLinkF .from_int16
  simp only [GoLinkF, FromS]
  intro i ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_from_int16_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem float_from_uint32_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (n : Nat) :
    runM (evalPrimArms ap (.float .from_uint32) [.uint 32 n]) p s = .ok (.float (goUToFloat 32 n), s) := by rfl
theorem link_float_from_uint32 : GoLink (.float .from_uint32) := by
  show GoLinkF .from_uint32
  simp only [GoLinkF, FromU]
  intro n ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_from_uint32_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem float_from_int32_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.float .from_int32) [.sint 32 i]) p s = .ok (.float (goSToFloat 32 i), s) := by rfl
theorem link_float_from_int32 : GoLink (.float .from_int32) := by
  show GoLinkF .from_int32
  simp only [GoLinkF, FromS]
  intro i ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_from_int32_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem float_from_uint64_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (n : Nat) :
    runM (evalPrimArms ap (.float .from_uint64) [.uint 64 n]) p s = .ok (.float (goUToFloat 64 n), s) := by rfl
theorem link_float_from_uint64 : GoLink (.float .from_uint64) := by
  show GoLinkF .from_uint64
  simp only [GoLinkF, FromU]
  intro n ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_from_uint64_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem float_from_int64_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.float .from_int64) [.sint 64 i]) p s = .ok (.float (goSToFloat 64 i), s) := by rfl
theorem link_float_from_int64 : GoLink (.float .from_int64) := by
  show GoLinkF .from_int64
  simp only [GoLinkF, FromS]
  intro i ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [float_from_int64_run] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem sint8_to_sint8_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 8 "to_sint8") [.sint 8 i]) p s = .ok (.sint 8 (Int8.ofInt i).toInt, s) := by rfl
theorem link_sint8_to_sint8 : GoLink (.sint 8 "to_sint8") := by
  show GoLinkS 8 "to_sint8"
  simp only [GoLinkS, SConv]
  intro i _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_to_sint8_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 8) ?_
  unfold goSConv wrapS
  rw [Int8.toInt_ofInt]

theorem sint8_to_sint16_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 8 "to_sint16") [.sint 8 i]) p s = .ok (.sint 16 (Int16.ofInt i).toInt, s) := by rfl
theorem link_sint8_to_sint16 : GoLink (.sint 8 "to_sint16") := by
  show GoLinkS 8 "to_sint16"
  simp only [GoLinkS, SConv]
  intro i _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_to_sint16_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 16) ?_
  unfold goSConv wrapS
  rw [Int16.toInt_ofInt]

theorem sint8_to_sint32_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 8 "to_sint32") [.sint 8 i]) p s = .ok (.sint 32 (Int32.ofInt i).toInt, s) := by rfl
theorem link_sint8_to_sint32 : GoLink (.sint 8 "to_sint32") := by
  show GoLinkS 8 "to_sint32"
  simp only [GoLinkS, SConv]
  intro i _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_to_sint32_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 32) ?_
  unfold goSConv wrapS
  rw [Int32.toInt_ofInt]

theorem sint8_to_sint64_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 8 "to_sint64") [.sint 8 i]) p s = .ok (.sint 64 (Int64.ofInt i).toInt, s) := by rfl
theorem link_sint8_to_sint64 : GoLink (.sint 8 "to_sint64") := by
  show GoLinkS 8 "to_sint64"
  simp only [GoLinkS, SConv]
  intro i _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint8_to_sint64_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 64) ?_
  unfold goSConv wrapS
  rw [Int64.toInt_ofInt]

theorem sint16_to_sint8_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 16 "to_sint8") [.sint 16 i]) p s = .ok (.sint 8 (Int8.ofInt i).toInt, s) := by rfl
theorem link_sint16_to_sint8 : GoLink (.sint 16 "to_sint8") := by
  show GoLinkS 16 "to_sint8"
  simp only [GoLinkS, SConv]
  intro i _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_to_sint8_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 8) ?_
  unfold goSConv wrapS
  rw [Int8.toInt_ofInt]

theorem sint16_to_sint16_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 16 "to_sint16") [.sint 16 i]) p s = .ok (.sint 16 (Int16.ofInt i).toInt, s) := by rfl
theorem link_sint16_to_sint16 : GoLink (.sint 16 "to_sint16") := by
  show GoLinkS 16 "to_sint16"
  simp only [GoLinkS, SConv]
  intro i _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_to_sint16_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 16) ?_
  unfold goSConv wrapS
  rw [Int16.toInt_ofInt]

theorem sint16_to_sint32_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 16 "to_sint32") [.sint 16 i]) p s = .ok (.sint 32 (Int32.ofInt i).toInt, s) := by rfl
theorem link_sint16_to_sint32 : GoLink (.sint 16 "to_sint32") := by
  show GoLinkS 16 "to_sint32"
  simp only [GoLinkS, SConv]
  intro i _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_to_sint32_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 32) ?_
  unfold goSConv wrapS
  rw [Int32.toInt_ofInt]

theorem sint16_to_sint64_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 16 "to_sint64") [.sint 16 i]) p s = .ok (.sint 64 (Int64.ofInt i).toInt, s) := by rfl
theorem link_sint16_to_sint64 : GoLink (.sint 16 "to_sint64") := by
  show GoLinkS 16 "to_sint64"
  simp only [GoLinkS, SConv]
  intro i _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint16_to_sint64_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 64) ?_
  unfold goSConv wrapS
  rw [Int64.toInt_ofInt]

theorem sint32_to_sint8_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 32 "to_sint8") [.sint 32 i]) p s = .ok (.sint 8 (Int8.ofInt i).toInt, s) := by rfl
theorem link_sint32_to_sint8 : GoLink (.sint 32 "to_sint8") := by
  show GoLinkS 32 "to_sint8"
  simp only [GoLinkS, SConv]
  intro i _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_to_sint8_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 8) ?_
  unfold goSConv wrapS
  rw [Int8.toInt_ofInt]

theorem sint32_to_sint16_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 32 "to_sint16") [.sint 32 i]) p s = .ok (.sint 16 (Int16.ofInt i).toInt, s) := by rfl
theorem link_sint32_to_sint16 : GoLink (.sint 32 "to_sint16") := by
  show GoLinkS 32 "to_sint16"
  simp only [GoLinkS, SConv]
  intro i _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_to_sint16_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 16) ?_
  unfold goSConv wrapS
  rw [Int16.toInt_ofInt]

theorem sint32_to_sint32_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 32 "to_sint32") [.sint 32 i]) p s = .ok (.sint 32 (Int32.ofInt i).toInt, s) := by rfl
theorem link_sint32_to_sint32 : GoLink (.sint 32 "to_sint32") := by
  show GoLinkS 32 "to_sint32"
  simp only [GoLinkS, SConv]
  intro i _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_to_sint32_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 32) ?_
  unfold goSConv wrapS
  rw [Int32.toInt_ofInt]

theorem sint32_to_sint64_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 32 "to_sint64") [.sint 32 i]) p s = .ok (.sint 64 (Int64.ofInt i).toInt, s) := by rfl
theorem link_sint32_to_sint64 : GoLink (.sint 32 "to_sint64") := by
  show GoLinkS 32 "to_sint64"
  simp only [GoLinkS, SConv]
  intro i _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint32_to_sint64_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 64) ?_
  unfold goSConv wrapS
  rw [Int64.toInt_ofInt]

theorem sint64_to_sint8_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 64 "to_sint8") [.sint 64 i]) p s = .ok (.sint 8 (Int8.ofInt i).toInt, s) := by rfl
theorem link_sint64_to_sint8 : GoLink (.sint 64 "to_sint8") := by
  show GoLinkS 64 "to_sint8"
  simp only [GoLinkS, SConv]
  intro i _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint64_to_sint8_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 8) ?_
  unfold goSConv wrapS
  rw [Int8.toInt_ofInt]

theorem sint64_to_sint16_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 64 "to_sint16") [.sint 64 i]) p s = .ok (.sint 16 (Int16.ofInt i).toInt, s) := by rfl
theorem link_sint64_to_sint16 : GoLink (.sint 64 "to_sint16") := by
  show GoLinkS 64 "to_sint16"
  simp only [GoLinkS, SConv]
  intro i _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint64_to_sint16_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 16) ?_
  unfold goSConv wrapS
  rw [Int16.toInt_ofInt]

theorem sint64_to_sint32_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 64 "to_sint32") [.sint 64 i]) p s = .ok (.sint 32 (Int32.ofInt i).toInt, s) := by rfl
theorem link_sint64_to_sint32 : GoLink (.sint 64 "to_sint32") := by
  show GoLinkS 64 "to_sint32"
  simp only [GoLinkS, SConv]
  intro i _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint64_to_sint32_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 32) ?_
  unfold goSConv wrapS
  rw [Int32.toInt_ofInt]

theorem sint64_to_sint64_run (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) (i : Int) :
    runM (evalPrimArms ap (.sint 64 "to_sint64") [.sint 64 i]) p s = .ok (.sint 64 (Int64.ofInt i).toInt, s) := by rfl
theorem link_sint64_to_sint64 : GoLink (.sint 64 "to_sint64") := by
  show GoLinkS 64 "to_sint64"
  simp only [GoLinkS, SConv]
  intro i _ _ ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [sint64_to_sint64_run] at h
  have h := (Prod.mk.inj (Except.ok.inj h)).1
  rw [← h]
  refine congrArg (Val.sint 64) ?_
  unfold goSConv wrapS
  rw [Int64.toInt_ofInt]

theorem pmerge_mem {α : Type} (le : α → α → Bool) :
    ∀ (n : Nat) (l r : List α), l.length + r.length = n → ∀ x ∈ pmerge le l r, x ∈ l ∨ x ∈ r := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l r hn x hx
    cases l with
    | nil => rw [pmerge] at hx; exact Or.inr hx
    | cons a l' =>
      cases r with
      | nil =>
        rw [pmerge] at hx
        · exact Or.inl hx
        · intro h; cases h
      | cons b r' =>
        rw [pmerge] at hx
        by_cases hle : le a b = true
        · rw [if_pos hle] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl List.mem_cons_self
          · rcases ih (l'.length + (b :: r').length) (by simp at hn ⊢; omega) l' (b :: r') rfl x hx with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · exact Or.inr h
        · rw [if_neg hle] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr List.mem_cons_self
          · rcases ih ((a :: l').length + r'.length) (by simp at hn ⊢; omega) (a :: l') r' rfl x hx with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_cons_of_mem _ h)

theorem msort_mem {α : Type} (le : α → α → Bool) :
    ∀ (n : Nat) (xs : List α), xs.length = n → ∀ x ∈ msort le xs, x ∈ xs := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro xs hn x hx
    rw [msort] at hx
    by_cases hc : xs.length < 2
    · rw [dif_pos hc] at hx; exact hx
    · rw [dif_neg hc] at hx
      have e1 : (xs.take ((xs.length + 1) / 2)).length < n := by simp only [List.length_take]; omega
      have e2 : (xs.drop ((xs.length + 1) / 2)).length < n := by simp only [List.length_drop]; omega
      rcases pmerge_mem le _ _ _ rfl x hx with h | h
      · exact List.mem_of_mem_take (ih _ e1 _ rfl x h)
      · exact List.mem_of_mem_drop (ih _ e2 _ rfl x h)

theorem mergeM_denotes {ap : Val → List Val → EvalM Val} {p : Program} {f : Val} {g : Val → Val → Bool}
    {S : List Val} (hd : DenotesLe ap p f S g) :
    ∀ (n : Nat) (l r : List Val), l.length + r.length = n → (∀ x ∈ l, x ∈ S) → (∀ y ∈ r, y ∈ S) →
      ∀ (s : EvalState) (res : List Val) (s' : EvalState),
        runM (mergeM ap f l r) p s = .ok (res, s') → res = pmerge g l r := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l r hn hl hr s res s' h
    cases l with
    | nil =>
      rw [mergeM] at h
      obtain ⟨rfl, -⟩ := runM_pure_ok' h
      rw [pmerge]
    | cons a l' =>
      cases r with
      | nil =>
        rw [mergeM] at h
        obtain ⟨rfl, -⟩ := runM_pure_ok' h
        rw [pmerge]
        all_goals (intro hh; cases hh)
      | cons b r' =>
        rw [mergeM] at h
        obtain ⟨w, s0, h3, h1⟩ := runM_bind_inv _ _ _ _ _ _ h
        obtain ⟨bb, s1, h4, h2⟩ := runM_bind_inv _ _ _ _ _ _ h1
        obtain ⟨hb, -⟩ := boolOf_ok' h4
        subst hb
        have hg := hd a (hl a List.mem_cons_self) b (hr b List.mem_cons_self) _ _ _ h3
        rw [pmerge, hg]
        cases bb
        · simp only [Bool.false_eq_true, ite_false] at h2 ⊢
          obtain ⟨rs, s2, h5, h6⟩ := runM_bind_inv _ _ _ _ _ _ h2
          obtain ⟨rfl, -⟩ := runM_pure_ok' h6
          rw [ih ((a :: l').length + r'.length) (by simp at hn ⊢; omega) (a :: l') r' rfl hl
            (fun y hy => hr y (List.mem_cons_of_mem _ hy)) _ _ _ h5]
        · simp only [ite_true] at h2 ⊢
          obtain ⟨rs, s2, h5, h6⟩ := runM_bind_inv _ _ _ _ _ _ h2
          obtain ⟨rfl, -⟩ := runM_pure_ok' h6
          rw [ih (l'.length + (b :: r').length) (by simp at hn ⊢; omega) l' (b :: r') rfl
            (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hr _ _ _ h5]

theorem mergeSortM_denotes {ap : Val → List Val → EvalM Val} {p : Program} {f : Val} {g : Val → Val → Bool}
    {S : List Val} (hd : DenotesLe ap p f S g) :
    ∀ (n : Nat) (xs : List Val), xs.length = n → (∀ x ∈ xs, x ∈ S) →
      ∀ (s : EvalState) (res : List Val) (s' : EvalState),
        runM (mergeSortM ap f xs) p s = .ok (res, s') → res = msort g xs := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro xs hn hs s res s' h
    rw [mergeSortM] at h
    rw [msort]
    by_cases hc : xs.length < 2
    · rw [dif_pos hc] at h ⊢
      obtain ⟨rfl, -⟩ := runM_pure_ok' h
      rfl
    · rw [dif_neg hc] at h ⊢
      have e1 : (xs.take ((xs.length + 1) / 2)).length < n := by simp only [List.length_take]; omega
      have e2 : (xs.drop ((xs.length + 1) / 2)).length < n := by simp only [List.length_drop]; omega
      obtain ⟨l', s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      obtain ⟨r', s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
      have hl := ih _ e1 _ rfl (fun x hx => hs x (List.mem_of_mem_take hx)) _ _ _ h1
      have hr := ih _ e2 _ rfl (fun x hx => hs x (List.mem_of_mem_drop hx)) _ _ _ h3
      subst hl; subst hr
      exact mergeM_denotes hd _ _ _ rfl
        (fun x hx => hs x (List.mem_of_mem_take (msort_mem g _ _ rfl x hx)))
        (fun x hx => hs x (List.mem_of_mem_drop (msort_mem g _ _ rfl x hx))) _ _ _ h4

theorem link_list_merge_sort : GoLink .list_merge_sort := by
  intro xs f g ap p s s' v hl hd h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have e1 : (Except.ok ((xs, false), s) : Res (List Val × Bool)) = .ok ((ys, arr), s1) := h1
  cases e1
  obtain ⟨rs, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h4
  have := mergeSortM_denotes hd _ xs rfl (fun x hx => hx) _ _ _ h3
  rw [this, goMergeSort_eq]
  rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
/-- **Every primitive of the table is linked.** -/
theorem goLink_of_linked {op : Prim} (h : goLinked op = true) : GoLink op := by
  cases op
  case nat_add => exact link_nat_add
  case nat_sub => exact link_nat_sub
  case nat_mul => exact link_nat_mul
  case nat_div => exact link_nat_div
  case nat_mod => exact link_nat_mod
  case nat_eq => exact link_nat_eq
  case nat_lt => exact link_nat_lt
  case nat_le => exact link_nat_le
  case int_add => exact link_int_add
  case int_sub => exact link_int_sub
  case int_mul => exact link_int_mul
  case int_div => exact link_int_div
  case int_mod => exact link_int_mod
  case int_eq => exact link_int_eq
  case int_lt => exact link_int_lt
  case int_le => exact link_int_le
  case list_nil => exact link_list_nil
  case list_cons => exact link_list_cons
  case bool_not => exact link_bool_not
  case bool_and => exact link_bool_and
  case bool_or => exact link_bool_or
  case option_some => exact link_option_some
  case option_none => exact link_option_none
  case option_is_some => exact link_option_is_some
  case option_is_none => exact link_option_is_none
  case option_get_d => exact link_option_get_d
  case prod_mk => exact link_prod_mk
  case prod_fst => exact link_prod_fst
  case prod_snd => exact link_prod_snd
  case list_length => exact link_list_length
  case list_is_empty => exact link_list_is_empty
  case array_size => exact link_array_size
  case list_append => exact link_list_append
  case string_append => exact link_string_append
  case string_eq => exact link_string_eq
  case list_map => exact link_list_map
  case list_foldl => exact link_list_foldl
  case list_filter => exact link_list_filter
  case list_all => exact link_list_all
  case list_any => exact link_list_any
  case list_head => exact link_list_head
  case list_last => exact link_list_last
  case list_head_d => exact link_list_head_d
  case list_reverse => exact link_list_reverse
  case list_take => exact link_list_take
  case list_dropn => exact link_list_dropn
  case list_erase_idx => exact link_list_erase_idx
  case list_range => exact link_list_range
  case array_push => exact link_array_push
  case array_get_d => exact link_array_get_d
  case array_extract => exact link_array_extract
  case list_sum => exact link_list_sum
  case option_map => exact link_option_map
  case except_ok => exact link_except_ok
  case except_error => exact link_except_error
  case nat_repr => exact link_nat_repr
  case int_repr => exact link_int_repr
  case string_length => exact link_string_length
  case string_push => exact link_string_push
  case char_eq => exact link_char_eq
  case char_lt => exact link_char_lt
  case char_le => exact link_char_le
  case char_to_nat => exact link_char_to_nat
  case char_of_nat => exact link_char_of_nat
  case int_of_nat => exact link_int_of_nat
  case int_neg => exact link_int_neg
  case int_to_nat => exact link_int_to_nat
  case int_nat_abs => exact link_int_nat_abs
  case nat_max => exact link_nat_max
  case nat_min => exact link_nat_min
  case nat_pow => exact link_nat_pow
  case uint w op =>
    have hop : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "div" ∨ op = "mod" ∨ op = "eq" ∨
        op = "lt" ∨ op = "le" ∨ op = "to_nat" ∨ op = "of_nat" ∨ op = "and" ∨ op = "or" ∨ op = "xor" ∨
        op = "shl" ∨ op = "shr" ∨ op = "not" := by
      simp [goLinked, goLinkedPrims] at h
      grind
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact link_uint_add w
    · exact link_uint_sub w
    · exact link_uint_mul w
    · exact link_uint_div w
    · exact link_uint_mod w
    · exact link_uint_eq w
    · exact link_uint_lt w
    · exact link_uint_le w
    · exact link_uint_to_nat w
    · exact link_uint_of_nat w
    · exact link_uint_and w
    · exact link_uint_or w
    · exact link_uint_xor w
    · exact link_uint_shl w
    · exact link_uint_shr w
    · exact link_uint_not w
  case sint b op =>
    by_cases hc : op = "to_sint8" ∨ op = "to_sint16" ∨ op = "to_sint32" ∨ op = "to_sint64"
    · have hb : b = 8 ∨ b = 16 ∨ b = 32 ∨ b = 64 := by
        simp [goLinked, goLinkedPrims] at h
        grind
      rcases hc with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        first
          | exact link_sint8_to_sint8
          | exact link_sint8_to_sint16
          | exact link_sint8_to_sint32
          | exact link_sint8_to_sint64
          | exact link_sint16_to_sint8
          | exact link_sint16_to_sint16
          | exact link_sint16_to_sint32
          | exact link_sint16_to_sint64
          | exact link_sint32_to_sint8
          | exact link_sint32_to_sint16
          | exact link_sint32_to_sint32
          | exact link_sint32_to_sint64
          | exact link_sint64_to_sint8
          | exact link_sint64_to_sint16
          | exact link_sint64_to_sint32
          | exact link_sint64_to_sint64
    by_cases hc4 : op = "neg" ∨ op = "not" ∨ op = "to_uint"
    · have hb : b = 8 ∨ b = 16 ∨ b = 32 ∨ b = 64 := by
        simp [goLinked, goLinkedPrims] at h
        grind
      rcases hc4 with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        first
          | exact link_sint8_neg
          | exact link_sint16_neg
          | exact link_sint32_neg
          | exact link_sint64_neg
          | exact link_sint8_not
          | exact link_sint16_not
          | exact link_sint32_not
          | exact link_sint64_not
          | exact link_sint8_to_uint
          | exact link_sint16_to_uint
          | exact link_sint32_to_uint
          | exact link_sint64_to_uint
    by_cases hc3 : (b = 8 ∨ b = 16 ∨ b = 32) ∧ (op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "div" ∨
        op = "mod" ∨ op = "eq" ∨ op = "lt" ∨ op = "le")
    · obtain ⟨hb, hop⟩ := hc3
      rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first
          | exact link_sint8_add
          | exact link_sint16_add
          | exact link_sint32_add
          | exact link_sint8_sub
          | exact link_sint16_sub
          | exact link_sint32_sub
          | exact link_sint8_mul
          | exact link_sint16_mul
          | exact link_sint32_mul
          | exact link_sint8_div
          | exact link_sint16_div
          | exact link_sint32_div
          | exact link_sint8_mod
          | exact link_sint16_mod
          | exact link_sint32_mod
          | exact link_sint8_eq
          | exact link_sint16_eq
          | exact link_sint32_eq
          | exact link_sint8_lt
          | exact link_sint16_lt
          | exact link_sint32_lt
          | exact link_sint8_le
          | exact link_sint16_le
          | exact link_sint32_le
    by_cases hc2 : (op = "to_int" ∨ op = "to_nat" ∨ op = "of_nat" ∨ op = "of_int")
    · have hb : b = 8 ∨ b = 16 ∨ b = 32 ∨ b = 64 := by
        simp [goLinked, goLinkedPrims] at h
        grind
      rcases hc2 with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        first
          | exact link_sint8_to_int
          | exact link_sint16_to_int
          | exact link_sint32_to_int
          | exact link_sint64_to_int
          | exact link_sint8_to_nat
          | exact link_sint16_to_nat
          | exact link_sint32_to_nat
          | exact link_sint64_to_nat
          | exact link_sint8_of_nat
          | exact link_sint16_of_nat
          | exact link_sint32_of_nat
          | exact link_sint64_of_nat
          | exact link_sint8_of_int
          | exact link_sint16_of_int
          | exact link_sint32_of_int
          | exact link_sint64_of_int
    have hop : b = 64 ∧ (op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "div" ∨ op = "mod" ∨ op = "eq" ∨
        op = "lt" ∨ op = "le") := by
      simp [goLinked, goLinkedPrims] at h
      grind (splits := 400)
    obtain ⟨rfl, hop⟩ := hop
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact link_sint_add
    · exact link_sint_sub
    · exact link_sint_mul
    · exact link_sint_div
    · exact link_sint_mod
    · exact link_sint_eq
    · exact link_sint_lt
    · exact link_sint_le
  case float op =>
    have hop : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .neg ∨ op = .abs ∨ op = .sqrt ∨ op = .floor ∨
        op = .ceil ∨ op = .eq ∨ op = .lt ∨ op = .le ∨ op = .is_nan ∨ op = .is_inf ∨ op = .to_bits ∨ op = .of_bits ∨
        op = .from_uint8 ∨ op = .from_uint16 ∨ op = .from_uint32 ∨ op = .from_uint64 ∨ op = .from_int8 ∨
        op = .from_int16 ∨ op = .from_int32 ∨ op = .from_int64 := by
      cases op <;> simp [goLinked, goLinkedPrims] at h ⊢
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact link_float_add
    · exact link_float_sub
    · exact link_float_mul
    · exact link_float_div
    · exact link_float_neg
    · exact link_float_abs
    · exact link_float_sqrt
    · exact link_float_floor
    · exact link_float_ceil
    · exact link_float_eq
    · exact link_float_lt
    · exact link_float_le
    · exact link_float_is_nan
    · exact link_float_is_inf
    · exact link_float_to_bits
    · exact link_float_of_bits
    · exact link_float_from_uint8
    · exact link_float_from_uint16
    · exact link_float_from_uint32
    · exact link_float_from_uint64
    · exact link_float_from_int8
    · exact link_float_from_int16
    · exact link_float_from_int32
    · exact link_float_from_int64
  case list_find => exact link_list_find
  case string_intercalate => exact link_string_intercalate
  case string_to_utf8 => exact link_string_to_utf8
  case string_to_list => exact link_string_to_list
  case panic_unless => exact link_panic_unless
  case list_get_bang => exact link_list_get_bang
  case char_val => exact link_char_val
  case string_singleton => exact link_string_singleton
  case list_merge_sort => exact link_list_merge_sort
  case list_filter_map => exact link_list_filter_map
  case array_set => exact link_array_set
  case nat_land => exact link_nat_land
  case nat_lor => exact link_nat_lor
  case nat_xor => exact link_nat_xor
  case array_modify => exact link_array_modify
  case array_foldl => exact link_array_foldl
  case array_filter => exact link_array_filter
  case array_all => exact link_array_all
  case array_any => exact link_array_any
  case list_partition => exact link_list_partition
  case list_foldr => exact link_list_foldr
  case list_zip => exact link_list_zip
  case list_zip_with => exact link_list_zip_with
  case nat_shl => exact link_nat_shl
  case nat_shr => exact link_nat_shr
  all_goals simp [goLinked, goLinkedPrims] at h

end Correctness.EndToEnd.Go

/-- info: 'Correctness.EndToEnd.Go.goLink_of_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.Go.goLink_of_linked
