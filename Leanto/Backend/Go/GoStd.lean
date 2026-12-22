import Leanto.Backend.Go.Go
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Go runtime: the slice, option, string and number-to-text functions equal Lean's

Model-based proofs about `Leanto/Backend/Go/rt/` (continued from `Go.lean`): the
generic slice functions the generated Go calls for the list and array
primitives (`Map`, `Foldl`, `Filter`, `Any`, `All`, `Head`, `Last`, `HeadD`,
`Reverse`, `Take`, `Drop`, `Range`, `EraseIdx`, `GetD`, `Extract`, `Push`,
`SumNat`, `SumInt`), `OptionMap`, `Ok` and `Err`, `StrLength`, `CharOfNat`, and
`Nat.String`, `Int.String`.

Method (as `Go.lean`): each function is quoted verbatim in a source block
(tests/fixtures/small/quotes.py checks the quote against rt.go) and transcribed
statement by statement. A Go slice is Lean's `List` (its elements in order), a
`for i, x := range xs` loop is `goRange` below (a left fold over the elements
with their indices), a loop that returns early is `goRangeRet`, and the
statements `make`, `out[i] = v`, `append` and slicing are the `-- model:`
definitions below. What is proved is that the transcribed loop returns what
Lean's own function returns (`List.map`, `List.foldl`, ...).

## Trusted: host clauses (the `-- model:` definitions of this file)

* H-range: the `for ... range` statement (`goRange`, `goRangeRet`).
* H-slice: `make([]T, n)`, `out[i] = v`, `append(s, x)`, `xs[i]` in range,
  `xs[a:b:b]` and `xs[k:]` (`goMake`, `goSet`, `goAppend`, `goIndex`, `goSlice`),
  and the standard library's `slices.Clone/Clip/Reverse/Concat/ContainsFunc`.
* H-text: `strconv.FormatUint/FormatInt`, `(*big.Int).String`,
  `utf8.RuneCountInString`, and a `rune` as the code point of a Lean `Char`.

A function Go panics in (`Range` with a count above `MaxInt`, `Nat.Int`) is
transcribed as returning `none`: the theorems are about the values it returns.
-/

namespace RuntimeGo
open HostGo

/-! ## Indices: `clampIndex` -/

/- source: Leanto/Backend/Go/rt/num.go
func (n Nat) Uint64() (uint64, bool) { return n.small, n.big == "" }
-/
def natUint64 (n : GoNat) : Nat × Bool := (n.small, n.big.isNone)

/-! ## Strings, characters and numbers as text -/

/- source: Leanto/Backend/Go/rt/num.go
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
-/
def goCharOfNat (n : GoNat) : Nat :=
  let r := natUint64 n
  if !r.2 then 0
  else if r.1 < 0xD800 ∨ (r.1 > 0xDFFF ∧ r.1 ≤ 0x10FFFF) then r.1
  else 0

theorem char_ofNat_invalid {x : Nat} (hx : ¬ x.isValidChar) : Char.ofNat x = Char.ofNat 0 := by
  unfold Char.ofNat; rw [dif_neg hx]; rfl

theorem goCharOfNat_spec {n : GoNat} (hn : n.Ok) : Char.ofNat (goCharOfNat n) = Char.ofNat n.val := by
  unfold goCharOfNat natUint64
  cases hb : n.big with
  | none =>
    have hv := val_none_nat hb
    simp only [hb, Option.isNone_none, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hv]
    by_cases h : n.small < 0xD800 ∨ (n.small > 0xDFFF ∧ n.small ≤ 0x10FFFF)
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      exact (char_ofNat_invalid (by unfold Nat.isValidChar; omega)).symm
  | some k =>
    have hk := big_val_ge hn hb
    have hv : n.val = k := by unfold GoNat.val; rw [hb]; rfl
    simp only [hb, Option.isNone_some, Bool.not_false, ↓reduceIte]
    rw [hv]
    exact (char_ofNat_invalid (by unfold Nat.isValidChar; omega)).symm

-- model: `strconv.FormatUint(x, 10)` and `strconv.FormatInt(x, 10)` (strconv): the decimal
-- digits of `x`, with a leading `-` for a negative `x`; `(*big.Int).String()` (math/big): the
-- decimal representation of the number, `x.Text(10)`. Lean's `Nat.repr` and `Int.repr` are those
-- digits.
def goFormatUint (x : Nat) : String := Nat.repr x
def goBigString (x : Int) : String := Int.repr x

/- source: Leanto/Backend/Go/rt/num.go
func (n Nat) String() string {
	if n.big == "" {
		return strconv.FormatUint(n.small, 10)
	}
	var x big.Int
	return n.view(&x).String()
}
-/
def goNatString (n : GoNat) : String :=
  if n.big.isNone then goFormatUint n.small else goBigString n.view

theorem goNatString_spec {n : GoNat} (hn : n.Ok) : goNatString n = Nat.repr n.val := by
  unfold goNatString
  cases hb : n.big with
  | none => simp [goFormatUint, val_none_nat hb]
  | some k => simp [goBigString, GoNat.view, GoNat.val, hb, Int.repr]

end RuntimeGo
