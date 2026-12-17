import Leanto.Runtime.HostGoSpec
import Leanto.Runtime.HostGoBig
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Go runtime arithmetic equals Lean's (M4, proofs-0.8)

Model-based proofs about `runtime/go/rt/rt.go`: the `Nat` and `Int` arithmetic
core (the dual small/big representation, `Nat` at rt.go:278, `Int` at rt.go:617),
the shifts and `Pow`, the fixed-width division helpers `UDiv`/`UMod`/`SDiv`/`SMod`,
and the int64 conversions `SintOfNat`/`SintOfInt`.

Method:
* Each runtime function is transcribed and quoted verbatim in a source
  block, inserted from rt.go by line range. tests/correctness/run.sh fails if a
  quote is no longer a substring of rt.go, so the model cannot drift silently.
* The representation invariant (`GoNat.Ok`, `GoInt.Ok`) says what the runtime
  keeps: a value is in `small` when it fits, and otherwise in `big`, with
  canonical form (Nat: `small = 0` when big is set; Int: `small` is the sign).
* Each operation preserves the invariant and denotes Lean's primitive on the
  values, e.g. `(natAdd n m).val = n.val + m.val`, including the overflow from
  the small to the big representation.

## Trusted host clauses

These are `-- model:` definitions. Each cites the Go or math/big behaviour it
stands for.

* H-wrap, in HostGoSpec.lean: `wrap64` (int64 two's complement), `wrapS`
  (signed width N, via `Int.bmod`). `wrapU` is defined but not used.
* H-div, in HostGoSpec.lean: `goQuo` = `Int.tdiv` (truncating `/`), `goRem` =
  `Int.tmod` (`%` with the dividend's sign).
* H-bits, in HostGoSpec.lean: `bitsAdd64`, `bitsMul64` (math/bits `Add64`,
  `Mul64`).
* H-big, in HostGoBig.lean: `bigAdd`, `bigSub`, `bigMul`, `bigNeg`, `bigExp`,
  `bigQuo`, `bigRem` (truncated, as `big.Int.Quo`/`Rem`), `bigDiv`, `bigMod`
  (Euclidean, as `big.Int.Div`/`Mod`), `bigShl`, `bigRsh`, `bigCmp`.
* H-words: `GoNat.view` and `GoInt.view` read a value's big field as its
  mathematical value. That is the step where the word string (rt.go:278, 617)
  is trusted to denote the magnitude it was built from. It is not proved here.

Not trusted: the transcriptions (checked by run.sh) and Lean's own `Nat`, `Int`,
`BitVec` and `Int64` definitions and lemmas.

## Results

Proved (`#print axioms` shows only propext, Classical.choice, Quot.sound):
`natCmp_correct`, `natAdd_correct`, `natSub_correct`, `natMul_correct`,
`natDiv_correct`, `natMod_correct`, `natPow_correct`, `natShl_correct`,
`natShr_correct` (every input, see Fixed below), `intAdd_correct`, `intSub_correct`, `intMul_correct`,
`intNeg_correct`, `intDiv_correct` (Lean's `/`, Euclidean), `intMod_correct`
(Lean's `%`), `intCmp_correct`, `intToNat_correct`, `intNatAbs_correct`,
`natToInt_correct`, `uDiv_correct`, `uMod_correct` (any width w),
`sDiv_correct`, `sMod_correct` (int64), `sintOfNat64_correct`,
`sintOfInt64_correct`.

Refused, not wrong: `natShl` returns `none` where Go panics (a shift above
2^32-1 or a big shift count), and `natPow` returns `none` where Go panics (a big
exponent for a base above 1). The theorems on `some` results say what the value is.

Fixed (rt.go:549, `Nat.Shr`): a shift count above 2^32-1 of a big value
returned 0 whatever the value, but Lean's `n / 2^m` is not 0 when n has more
than 2^32 bits. `Shr` now returns 0 only when the shift count is at least the
value's bit length (`BitLen`), and shifts otherwise. `natShr_correct` holds
for every input the runtime can hold: its hypothesis is only that a big
value's `BitLen` is below 2^63 (H-size: BitLen is an int).

Not covered: `And`, `Or`, `Xor` (rt.go:576-594), `UNat`, `SIntAbs`,
`SIntToNat` and `SPow` (rt.go:850-915), the `Panic` helpers, and the
`Int`/`Nat` conversions to Go `int` and string (rt.go:403-434).
-/

namespace RuntimeGo
open HostGo

/-! ## Nat (rt.go:278): `small` is the uint64 value; `big` the value when ≥ 2^64 -/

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

/-- rt.go:326 `Nat.view`: the value as a big.Int (SetUint64 or SetBits, H-big). -/
def GoNat.view (n : GoNat) : Int := (n.val : Int)

/-- rt.go:335 `natOwned`: a (not negative) big.Int result as a canonical Nat. -/
/- source: runtime/go/rt/rt.go
func natOwned(z *big.Int) Nat {
	if z.IsUint64() {
		return Nat{small: z.Uint64()}
	}
	return Nat{big: ownedWords(z)}
}
-/
def natOwned (z : Int) : GoNat :=
  if z < 2 ^ 64 then ⟨z.toNat, none⟩ else ⟨0, some z.toNat⟩

/-- rt.go:442 `IsZero`: `n == Nat{}`. -/
/- source: runtime/go/rt/rt.go
func (n Nat) IsZero() bool { return n == Nat{} }
-/
def natIsZero (n : GoNat) : Bool := n.small == 0 && n.big == none

/-- rt.go:444 `Add`. -/
/- source: runtime/go/rt/rt.go
func (n Nat) Add(m Nat) Nat {
	if n.big == "" && m.big == "" {
		if s, c := bits.Add64(n.small, m.small, 0); c == 0 {
			return Nat{small: s}
		}
	}
	var x, y, z big.Int
	return natOwned(z.Add(n.view(&x), m.view(&y)))
}
-/
def natAdd (n m : GoNat) : GoNat :=
  if n.big = none ∧ m.big = none then
    let (s, c) := bitsAdd64 n.small m.small 0
    if c = 0 then ⟨s, none⟩ else natOwned (bigAdd n.view m.view)
  else natOwned (bigAdd n.view m.view)

/-- rt.go:500 `Cmp`, as the sign of the ordering. -/
/- source: runtime/go/rt/rt.go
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
-/
def natCmp (n m : GoNat) : Int :=
  if n.big = none ∧ m.big = none then
    if n.small < m.small then -1 else if n.small > m.small then 1 else 0
  else bigCmp n.view m.view

/-- rt.go:455 `Sub`: truncates at zero. `!m.Lt(n)` is `natCmp m n ≥ 0`. -/
/- source: runtime/go/rt/rt.go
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
-/
def natSub (n m : GoNat) : GoNat :=
  if natCmp m n < 0 then
    if n.big = none then ⟨n.small - m.small, none⟩
    else natOwned (bigSub n.view m.view)
  else ⟨0, none⟩

/-- rt.go:466 `Mul`. -/
/- source: runtime/go/rt/rt.go
func (n Nat) Mul(m Nat) Nat {
	if n.big == "" && m.big == "" {
		if hi, lo := bits.Mul64(n.small, m.small); hi == 0 {
			return Nat{small: lo}
		}
	}
	var x, y, z big.Int
	return natOwned(z.Mul(n.view(&x), m.view(&y)))
}
-/
def natMul (n m : GoNat) : GoNat :=
  if n.big = none ∧ m.big = none then
    let (hi, lo) := bitsMul64 n.small m.small
    if hi = 0 then ⟨lo, none⟩ else natOwned (bigMul n.view m.view)
  else natOwned (bigMul n.view m.view)

/-- rt.go:477 `Div`: 0 when m is 0. -/
/- source: runtime/go/rt/rt.go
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
-/
def natDiv (n m : GoNat) : GoNat :=
  if natIsZero m then ⟨0, none⟩
  else if n.big = none ∧ m.big = none then ⟨n.small / m.small, none⟩
  else natOwned (bigQuo n.view m.view)

/-- rt.go:489 `Mod`: n when m is 0. -/
/- source: runtime/go/rt/rt.go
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
-/
def natMod (n m : GoNat) : GoNat :=
  if natIsZero m then n
  else if n.big = none ∧ m.big = none then ⟨n.small % m.small, none⟩
  else natOwned (bigRem n.view m.view)

/-- rt.go:564 `Pow`. `none` is the runtime's panic (an exponent of 2^64 or more
that is not 0 or 1 at the base): a refusal, not a value. -/
/- source: runtime/go/rt/rt.go
func (n Nat) Pow(m Nat) Nat {
	if m.big != "" {
		if n.small <= 1 && n.big == "" {
			return n
		}
		panic("rt: Nat.Pow: exponent too large")
	}
	var x, y, z big.Int
	return natOwned(z.Exp(n.view(&x), m.view(&y), nil))
}
-/
def natPow (n m : GoNat) : Option GoNat :=
  if m.big ≠ none then
    if n.small ≤ 1 ∧ n.big = none then some n else none
  else some (natOwned (bigExp n.view m.small))

/-- rt.go:534 `Shl`. `none` is the runtime's panic for a shift above 2^32-1. -/
/- source: runtime/go/rt/rt.go
func (n Nat) Shl(m Nat) Nat {
	if n.IsZero() {
		return n
	}
	if m.big != "" || m.small > math.MaxUint32 {
		panic("rt: Nat.Shl: shift too large")
	}
	if n.big == "" && m.small < 64 && n.small>>(64-m.small) == 0 {
		return Nat{small: n.small << m.small}
	}
	var x, z big.Int
	return natOwned(z.Lsh(n.view(&x), uint(m.small)))
}
-/
def natShl (n m : GoNat) : Option GoNat :=
  if natIsZero n then some n
  else if m.big ≠ none ∨ m.small > 2 ^ 32 - 1 then none
  else if n.big = none ∧ m.small < 64 ∧ n.small / 2 ^ (64 - m.small) = 0 then
    some ⟨n.small * 2 ^ m.small, none⟩
  else some (natOwned (bigShl n.view m.small))

/-- rt.go:549 `Shr`: n / 2^m, with a big n shifted by at most its bit length. -/
/- source: runtime/go/rt/rt.go
func (n Nat) Shr(m Nat) Nat {
	if n.big == "" {
		if m.big != "" || m.small >= 64 {
			return Nat{}
		}
		return Nat{small: n.small >> m.small}
	}
	var x, z big.Int
	v := n.view(&x)
	// n < 2^BitLen, so n / 2^m is 0 when m >= BitLen. BitLen is an int, so
	// it is below 2^63: a big m is at least 2^64 and is never above it.
	// Otherwise m < BitLen, a shift the value's own size allows.
	if m.big != "" || m.small >= uint64(v.BitLen()) {
		return Nat{}
	}
	return natOwned(z.Rsh(v, uint(m.small)))
}
-/
def natShr (n m : GoNat) : GoNat :=
  if n.big = none then
    if m.big ≠ none ∨ 64 ≤ m.small then ⟨0, none⟩ else ⟨n.small / 2 ^ m.small, none⟩
  else if m.big ≠ none ∨ bigBitLen n.val ≤ m.small then ⟨0, none⟩
  else natOwned (bigRsh n.view m.small)

/-! ## Nat: the proofs -/

/-- The canonical Nat of a natural number (what `natOwned` returns for it). -/
def natOf (k : Nat) : GoNat := if k < 2 ^ 64 then ⟨k, none⟩ else ⟨0, some k⟩

theorem natOf_spec (k : Nat) : (natOf k).Ok ∧ (natOf k).val = k := by
  unfold natOf
  by_cases h : k < 2 ^ 64
  · rw [if_pos h]; exact ⟨h, rfl⟩
  · rw [if_neg h]; exact ⟨⟨by omega, rfl⟩, rfl⟩

theorem natOwned_nat (k : Nat) : natOwned (k : Int) = natOf k := by
  unfold natOwned natOf
  by_cases h : k < 2 ^ 64
  · rw [if_pos (by omega), if_pos h]; simp
  · rw [if_neg (by omega), if_neg h]; simp

/-- A small Nat (no big field) is canonical iff its value fits a uint64. -/
theorem ok_none_nat {n : GoNat} (h : n.big = none) : n.Ok ↔ n.small < 2 ^ 64 := by
  unfold GoNat.Ok; rw [h]

theorem val_none_nat {n : GoNat} (h : n.big = none) : n.val = n.small := by
  unfold GoNat.val; rw [h]; rfl

theorem ok_mk_none {s : Nat} (h : s < 2 ^ 64) : (⟨s, none⟩ : GoNat).Ok := h

theorem val_mk_none (s : Nat) : (⟨s, none⟩ : GoNat).val = s := rfl

/-- A big Nat's value is at least 2^64. -/
theorem big_val_ge {n : GoNat} (hn : n.Ok) {k : Nat} (hk : n.big = some k) : 2 ^ 64 ≤ k := by
  unfold GoNat.Ok at hn; rw [hk] at hn; exact hn.1

theorem natIsZero_iff {n : GoNat} (h : n.Ok) : natIsZero n = true ↔ n.val = 0 := by
  unfold natIsZero
  cases hb : n.big with
  | none =>
    have hs := (ok_none_nat hb).mp h
    rw [val_none_nat hb]
    simp [hb]
  | some k =>
    have := big_val_ge h hb
    have hv : n.val = k := by unfold GoNat.val; rw [hb]; rfl
    simp [hb, hv]
    omega

theorem natCmp_correct (n m : GoNat) :
    natCmp n m = if n.val < m.val then -1 else if n.val > m.val then 1 else 0 := by
  unfold natCmp bigCmp GoNat.view
  by_cases h : n.big = none ∧ m.big = none
  · rw [if_pos h, val_none_nat h.1, val_none_nat h.2]
    all_goals (repeat' split)
    all_goals first | rfl | omega
  · rw [if_neg h]
    all_goals (repeat' split)
    all_goals first | rfl | omega

theorem natCmp_lt_iff (n m : GoNat) : natCmp n m < 0 ↔ n.val < m.val := by
  rw [natCmp_correct]
  constructor
  · intro h; repeat' split at h <;> omega
  · intro h; repeat' split <;> omega

/-- rt.go:444. Lean's primitive: `Nat.add`. -/
theorem natAdd_correct (n m : GoNat) (hn : n.Ok) (hm : m.Ok) :
    (natAdd n m).Ok ∧ (natAdd n m).val = n.val + m.val := by
  unfold natAdd
  by_cases h : n.big = none ∧ m.big = none
  · obtain ⟨h1, h2⟩ := h
    have hn' := (ok_none_nat h1).mp hn
    have hm' := (ok_none_nat h2).mp hm
    have hv1 := val_none_nat h1
    have hv2 := val_none_nat h2
    rw [if_pos ⟨h1, h2⟩]
    dsimp only [bitsAdd64]
    by_cases hc : (n.small + m.small + 0) / 2 ^ 64 = 0
    · rw [if_pos hc]
      exact ⟨ok_mk_none (by omega), by rw [val_mk_none, hv1, hv2]; omega⟩
    · rw [if_neg hc]
      have e : bigAdd n.view m.view = ((n.val + m.val : Nat) : Int) := by
        unfold bigAdd GoNat.view; push_cast; rfl
      rw [e, natOwned_nat]; exact natOf_spec _
  · rw [if_neg h]
    have e : bigAdd n.view m.view = ((n.val + m.val : Nat) : Int) := by
      unfold bigAdd GoNat.view; push_cast; rfl
    rw [e, natOwned_nat]; exact natOf_spec _

/-- rt.go:455. Lean's primitive: `Nat.sub` (truncated at zero). -/
theorem natSub_correct (n m : GoNat) (hn : n.Ok) (hm : m.Ok) :
    (natSub n m).Ok ∧ (natSub n m).val = n.val - m.val := by
  unfold natSub
  by_cases hc : natCmp m n < 0
  · rw [if_pos hc]
    have hlt : m.val < n.val := (natCmp_lt_iff m n).mp hc
    by_cases hb : n.big = none
    · rw [if_pos hb]
      have hsn : n.small < 2 ^ 64 := (ok_none_nat hb).mp hn
      have hvn := val_none_nat hb
      have hm0 : m.big = none := by
        cases hmb : m.big with
        | none => rfl
        | some k =>
          have h2 := big_val_ge hm hmb
          have hv : m.val = k := by unfold GoNat.val; rw [hmb]; rfl
          omega
      have hvm := val_none_nat hm0
      exact ⟨ok_mk_none (by omega), by rw [val_mk_none, hvn, hvm]⟩
    · rw [if_neg hb]
      have e : bigSub n.view m.view = ((n.val - m.val : Nat) : Int) := by
        unfold bigSub GoNat.view; omega
      rw [e, natOwned_nat]; exact natOf_spec _
  · rw [if_neg hc]
    have hle : n.val ≤ m.val := by
      have := natCmp_lt_iff m n; omega
    exact ⟨ok_mk_none (by decide), by rw [val_mk_none]; omega⟩

theorem natMul_correct (n m : GoNat) (hn : n.Ok) (hm : m.Ok) :
    (natMul n m).Ok ∧ (natMul n m).val = n.val * m.val := by
  unfold natMul
  by_cases h : n.big = none ∧ m.big = none
  · obtain ⟨h1, h2⟩ := h
    have hn' := (ok_none_nat h1).mp hn
    have hm' := (ok_none_nat h2).mp hm
    have hv1 := val_none_nat h1
    have hv2 := val_none_nat h2
    rw [if_pos ⟨h1, h2⟩]
    dsimp only [bitsMul64]
    by_cases hc : (n.small * m.small) / 2 ^ 64 = 0
    · rw [if_pos hc]
      refine ⟨ok_mk_none (Nat.mod_lt _ (by decide)), ?_⟩
      rw [val_mk_none, hv1, hv2]
      generalize n.small * m.small = p at hc ⊢
      omega
    · rw [if_neg hc]
      have e : bigMul n.view m.view = ((n.val * m.val : Nat) : Int) := by
        unfold bigMul GoNat.view; push_cast; rfl
      rw [e, natOwned_nat]; exact natOf_spec _
  · rw [if_neg h]
    have e : bigMul n.view m.view = ((n.val * m.val : Nat) : Int) := by
      unfold bigMul GoNat.view; push_cast; rfl
    rw [e, natOwned_nat]; exact natOf_spec _

/-- rt.go:477. Lean's primitive: `Nat.div`, which is 0 when the divisor is 0. -/
theorem natDiv_correct (n m : GoNat) (hn : n.Ok) (hm : m.Ok) :
    (natDiv n m).Ok ∧ (natDiv n m).val = n.val / m.val := by
  unfold natDiv
  by_cases hz : natIsZero m = true
  · rw [if_pos hz]
    have hv : m.val = 0 := (natIsZero_iff hm).mp hz
    rw [hv, Nat.div_zero]
    exact ⟨ok_mk_none (by decide), rfl⟩
  · rw [if_neg hz]
    by_cases h : n.big = none ∧ m.big = none
    · obtain ⟨h1, h2⟩ := h
      have hsn : n.small < 2 ^ 64 := (ok_none_nat h1).mp hn
      have hv1 := val_none_nat h1
      have hv2 := val_none_nat h2
      rw [if_pos ⟨h1, h2⟩]
      exact ⟨ok_mk_none (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hsn), by rw [val_mk_none, hv1, hv2]⟩
    · rw [if_neg h]
      have e : bigQuo n.view m.view = ((n.val / m.val : Nat) : Int) := by
        unfold bigQuo GoNat.view; exact (Int.ofNat_tdiv _ _).symm
      rw [e, natOwned_nat]; exact natOf_spec _

/-- rt.go:489. Lean's primitive: `Nat.mod`, which is the dividend when the divisor is 0. -/
theorem natMod_correct (n m : GoNat) (hn : n.Ok) (hm : m.Ok) :
    (natMod n m).Ok ∧ (natMod n m).val = n.val % m.val := by
  unfold natMod
  by_cases hz : natIsZero m = true
  · rw [if_pos hz]
    have hv : m.val = 0 := (natIsZero_iff hm).mp hz
    rw [hv, Nat.mod_zero]
    exact ⟨hn, rfl⟩
  · rw [if_neg hz]
    by_cases h : n.big = none ∧ m.big = none
    · obtain ⟨h1, h2⟩ := h
      have hsn : n.small < 2 ^ 64 := (ok_none_nat h1).mp hn
      have hv1 := val_none_nat h1
      have hv2 := val_none_nat h2
      rw [if_pos ⟨h1, h2⟩]
      exact ⟨ok_mk_none (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hsn), by rw [val_mk_none, hv1, hv2]⟩
    · rw [if_neg h]
      have e : bigRem n.view m.view = ((n.val % m.val : Nat) : Int) := by
        unfold bigRem GoNat.view; exact (Int.ofNat_tmod _ _).symm
      rw [e, natOwned_nat]; exact natOf_spec _

/-- rt.go:564. Lean's primitive: `Nat.pow`. A `none` result is the runtime's
panic (an exponent of 2^64 or more, at a base above 1): a refusal. -/
theorem natPow_correct (n m : GoNat) (hn : n.Ok) (hm : m.Ok) (r : GoNat)
    (h : natPow n m = some r) : r.Ok ∧ r.val = n.val ^ m.val := by
  unfold natPow at h
  by_cases hb : m.big = none
  · rw [if_neg (fun hc => hc hb)] at h
    have h' := Option.some.inj h
    subst h'
    have hvm := val_none_nat hb
    have e : bigExp n.view m.small = ((n.val ^ m.val : Nat) : Int) := by
      unfold GoNat.view bigExp; rw [hvm]; push_cast; rfl
    rw [e, natOwned_nat]
    exact natOf_spec _
  · rw [if_pos hb] at h
    have hge : 2 ^ 64 ≤ m.val := by
      cases hmb : m.big with
      | none => exact absurd hmb hb
      | some k =>
        have h2 := big_val_ge hm hmb
        have hv : m.val = k := by unfold GoNat.val; rw [hmb]; rfl
        omega
    split at h
    · rename_i hsmall
      cases h
      have hn1 : n.small ≤ 1 ∧ n.big = none := hsmall
      have hvn := val_none_nat hn1.2
      have hpos : m.val ≠ 0 := by omega
      refine ⟨hn, ?_⟩
      rw [hvn]
      rcases (show n.small = 0 ∨ n.small = 1 by omega) with h0 | h1
      · rw [h0, Nat.zero_pow (Nat.pos_of_ne_zero hpos)]
      · rw [h1, Nat.one_pow]
    · cases h

/-! ## Int (rt.go:617): `small` is the int64 value, or the sign (1 or -1) when `big` holds it -/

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

/-- rt.go:653 `Int.view`: the value as a big.Int (H-big). -/
/- source: runtime/go/rt/rt.go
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
-/
def GoInt.view (a : GoInt) : Int := a.val

/-- rt.go:644 `intOwned`: a big.Int result as a canonical Int. -/
/- source: runtime/go/rt/rt.go
func intOwned(z *big.Int) Int {
	if z.IsInt64() {
		return Int{small: z.Int64()}
	}
	return Int{small: int64(z.Sign()), big: ownedWords(z)}
}
-/
def intOwned (z : Int) : GoInt :=
  if -2 ^ 63 ≤ z ∧ z < 2 ^ 63 then ⟨z, none⟩ else ⟨if 0 < z then 1 else -1, some z⟩

/-- rt.go:603 `Nat.ToInt` (Lean's `Int.ofNat`). -/
/- source: runtime/go/rt/rt.go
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
-/
def natToInt (n : GoNat) : GoInt :=
  match n.big with
  | some m => ⟨1, some (m : Int)⟩
  | none => if n.small ≤ 2 ^ 63 - 1 then ⟨(n.small : Int), none⟩ else ⟨1, some (n.small : Int)⟩

/-- rt.go:728 `absU`: |x| as a uint64; for MinInt64 the negation wraps to 2^63. -/
/- source: runtime/go/rt/rt.go
func absU(x int64) uint64 {
	if x < 0 {
		return uint64(-x)
	}
	return uint64(x)
}
-/
def absU (x : Int) : Nat := if x < 0 then (-x).toNat else x.toNat

/-- rt.go:692 `Int.Add`. -/
/- source: runtime/go/rt/rt.go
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
-/
def intAdd (a b : GoInt) : GoInt :=
  if a.big = none ∧ b.big = none then
    let s := wrap64 (a.small + b.small)
    if (decide (a.small < s)) = (decide (0 < b.small)) then ⟨s, none⟩
    else intOwned (bigAdd a.view b.view)
  else intOwned (bigAdd a.view b.view)

/-- rt.go:703 `Int.Sub`. -/
/- source: runtime/go/rt/rt.go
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
-/
def intSub (a b : GoInt) : GoInt :=
  if a.big = none ∧ b.big = none then
    let s := wrap64 (a.small - b.small)
    if (decide (s < a.small)) = (decide (0 < b.small)) then ⟨s, none⟩
    else intOwned (bigSub a.view b.view)
  else intOwned (bigSub a.view b.view)

/-- rt.go:714 `Int.Mul`. -/
/- source: runtime/go/rt/rt.go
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
-/
def intMul (a b : GoInt) : GoInt :=
  if a.big = none ∧ b.big = none ∧ a.small ≠ -2 ^ 63 ∧ b.small ≠ -2 ^ 63 then
    let (hi, lo) := bitsMul64 (absU a.small) (absU b.small)
    if hi = 0 ∧ lo ≤ 2 ^ 63 - 1 then
      if (decide (a.small < 0)) = (decide (b.small < 0)) then ⟨(lo : Int), none⟩
      else ⟨-(lo : Int), none⟩
    else intOwned (bigMul a.view b.view)
  else intOwned (bigMul a.view b.view)

/-- rt.go:735 `Int.Neg`. -/
/- source: runtime/go/rt/rt.go
func (a Int) Neg() Int {
	if a.big == "" && a.small != math.MinInt64 {
		return Int{small: -a.small}
	}
	var x, z big.Int
	return intOwned(z.Neg(a.view(&x)))
}
-/
def intNeg (a : GoInt) : GoInt :=
  if a.big = none ∧ a.small ≠ -2 ^ 63 then ⟨-a.small, none⟩
  else intOwned (bigNeg a.view)

/-- rt.go:745 `b == (Int{})`. -/
def intIsZero (b : GoInt) : Bool := b.small == 0 && b.big == none

/-- rt.go:745 `Int.Div`: Euclidean (Lean's `/`), 0 when b is 0. -/
/- source: runtime/go/rt/rt.go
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
-/
def intDiv (a b : GoInt) : GoInt :=
  if intIsZero b then ⟨0, none⟩
  else if a.big = none ∧ b.big = none ∧ ¬(a.small = -2 ^ 63 ∧ b.small = -1) then
    if goRem a.small b.small < 0 then
      (if 0 < b.small then ⟨goQuo a.small b.small - 1, none⟩ else ⟨goQuo a.small b.small + 1, none⟩)
    else ⟨goQuo a.small b.small, none⟩
  else intOwned (bigDiv a.view b.view)

/-- rt.go:765 `Int.Mod`: Euclidean (Lean's `%`), a when b is 0. -/
/- source: runtime/go/rt/rt.go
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
-/
def intMod (a b : GoInt) : GoInt :=
  if intIsZero b then a
  else if a.big = none ∧ b.big = none ∧ b.small ≠ -1 then
    if goRem a.small b.small < 0 then
      (if 0 < b.small then ⟨goRem a.small b.small + b.small, none⟩
       else ⟨goRem a.small b.small - b.small, none⟩)
    else ⟨goRem a.small b.small, none⟩
  else intOwned (bigMod a.view b.view)

/-- rt.go:784 `Int.Cmp`, as the sign of the ordering. -/
/- source: runtime/go/rt/rt.go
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
-/
def intCmp (a b : GoInt) : Int :=
  if a.big = none ∧ b.big = none then
    if a.small < b.small then -1 else if a.small > b.small then 1 else 0
  else bigCmp a.view b.view

/-- rt.go:812 `Int.NatAbs`. -/
/- source: runtime/go/rt/rt.go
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
-/
def intNatAbs (a : GoInt) : GoNat :=
  if a.big = none then ⟨absU a.small, none⟩
  else if a.view.natAbs < 2 ^ 64 then ⟨a.view.natAbs, none⟩ else ⟨0, some a.view.natAbs⟩

/-- rt.go:804 `Int.ToNat`: negative values become 0. -/
/- source: runtime/go/rt/rt.go
func (a Int) ToNat() Nat {
	if a.small < 0 { // a negative value, or the sign of one
		return Nat{}
	}
	return a.NatAbs()
}
-/
def intToNat (a : GoInt) : GoNat :=
  if a.small < 0 then ⟨0, none⟩ else intNatAbs a

/-! ## Int: the proofs -/

theorem ok_none_int {a : GoInt} (h : a.big = none) :
    a.Ok ↔ -2 ^ 63 ≤ a.small ∧ a.small < 2 ^ 63 := by
  unfold GoInt.Ok; rw [h]

theorem val_none_int {a : GoInt} (h : a.big = none) : a.val = a.small := by
  unfold GoInt.val; rw [h]; rfl

theorem val_some_int {a : GoInt} {k : Int} (h : a.big = some k) : a.val = k := by
  unfold GoInt.val; rw [h]; rfl

theorem ok_mk_int {s : Int} (h : -2 ^ 63 ≤ s ∧ s < 2 ^ 63) : (⟨s, none⟩ : GoInt).Ok := h

theorem val_mk_int (s : Int) : (⟨s, none⟩ : GoInt).val = s := rfl

/-- Lean's `/` on Int is `Int.ediv`, `%` is `Int.emod` (checked: `(-7)/2 = -4`, `(-7)%2 = 1`). -/
theorem intOwned_spec (z : Int) : (intOwned z).Ok ∧ (intOwned z).val = z := by
  unfold intOwned
  by_cases h : -2 ^ 63 ≤ z ∧ z < 2 ^ 63
  · rw [if_pos h]; exact ⟨h, rfl⟩
  · rw [if_neg h]; exact ⟨⟨by omega, rfl⟩, rfl⟩

theorem wrap64_range (x : Int) : -2 ^ 63 ≤ wrap64 x ∧ wrap64 x < 2 ^ 63 := by
  unfold wrap64; omega

theorem wrap64_eq_self {x : Int} (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) : wrap64 x = x := by
  unfold wrap64; omega

/-- The int64 wrap is `Int.bmod 2^64`, Lean's two's-complement reduction. -/
theorem wrap64_eq_bmod (x : Int) : wrap64 x = x.bmod (2 ^ 64) := by
  unfold wrap64
  rw [Int.bmod_def]
  have h : ((2 ^ 64 : Nat) : Int) = 2 ^ 64 := by rfl
  rw [h]
  split <;> omega

/-- For int64 operands, the guard of `Int.Add` holds exactly when the sum fits. -/
theorem guard_add_iff (a b : Int) (ha : -2 ^ 63 ≤ a ∧ a < 2 ^ 63)
    (hb : -2 ^ 63 ≤ b ∧ b < 2 ^ 63) :
    decide (a < wrap64 (a + b)) = decide (0 < b) ↔ -2 ^ 63 ≤ a + b ∧ a + b < 2 ^ 63 := by
  rw [decide_eq_decide]
  unfold wrap64
  omega

theorem guard_sub_iff (a b : Int) (ha : -2 ^ 63 ≤ a ∧ a < 2 ^ 63)
    (hb : -2 ^ 63 ≤ b ∧ b < 2 ^ 63) :
    decide (wrap64 (a - b) < a) = decide (0 < b) ↔ -2 ^ 63 ≤ a - b ∧ a - b < 2 ^ 63 := by
  rw [decide_eq_decide]
  unfold wrap64
  omega

theorem intAdd_correct (a b : GoInt) (ha : a.Ok) (hb : b.Ok) :
    (intAdd a b).Ok ∧ (intAdd a b).val = a.val + b.val := by
  unfold intAdd
  dsimp only
  by_cases h : a.big = none ∧ b.big = none
  · obtain ⟨h1, h2⟩ := h
    have ha' := (ok_none_int h1).mp ha
    have hb' := (ok_none_int h2).mp hb
    have hv1 := val_none_int h1
    have hv2 := val_none_int h2
    rw [if_pos ⟨h1, h2⟩]
    by_cases hg : decide (a.small < wrap64 (a.small + b.small)) = decide (0 < b.small)
    · rw [if_pos hg]
      have hr := (guard_add_iff a.small b.small ha' hb').mp hg
      exact ⟨ok_mk_int (wrap64_range _), by rw [val_mk_int, hv1, hv2, wrap64_eq_self hr.1 hr.2]⟩
    · rw [if_neg hg]
      exact intOwned_spec _
  · rw [if_neg h]
    exact intOwned_spec _

theorem intSub_correct (a b : GoInt) (ha : a.Ok) (hb : b.Ok) :
    (intSub a b).Ok ∧ (intSub a b).val = a.val - b.val := by
  unfold intSub
  dsimp only
  by_cases h : a.big = none ∧ b.big = none
  · obtain ⟨h1, h2⟩ := h
    have ha' := (ok_none_int h1).mp ha
    have hb' := (ok_none_int h2).mp hb
    have hv1 := val_none_int h1
    have hv2 := val_none_int h2
    rw [if_pos ⟨h1, h2⟩]
    by_cases hg : decide (wrap64 (a.small - b.small) < a.small) = decide (0 < b.small)
    · rw [if_pos hg]
      have hr := (guard_sub_iff a.small b.small ha' hb').mp hg
      exact ⟨ok_mk_int (wrap64_range _), by rw [val_mk_int, hv1, hv2, wrap64_eq_self hr.1 hr.2]⟩
    · rw [if_neg hg]
      exact intOwned_spec _
  · rw [if_neg h]
    exact intOwned_spec _

theorem intNeg_correct (a : GoInt) (ha : a.Ok) :
    (intNeg a).Ok ∧ (intNeg a).val = -a.val := by
  unfold intNeg
  by_cases h : a.big = none ∧ a.small ≠ -2 ^ 63
  · rw [if_pos h]
    have ha' := (ok_none_int h.1).mp ha
    have hv := val_none_int h.1
    exact ⟨ok_mk_int ⟨by omega, by omega⟩, by rw [val_mk_int, hv]⟩
  · rw [if_neg h]
    exact intOwned_spec _

/-- Lean's `Int.ediv` as Go's truncated division corrected to Euclid, for a nonzero divisor. -/
theorem tdiv_fix_eq_ediv (a b : Int) (hb : b ≠ 0) :
    (if goRem a b < 0 then (if 0 < b then goQuo a b - 1 else goQuo a b + 1) else goQuo a b)
      = a / b := by
  unfold goRem goQuo
  have hcorr0 : (0 ≤ a ∨ b ∣ a) ↔ 0 ≤ a.tmod b := by
    constructor
    · intro h
      rcases h with ha | hd
      · exact Int.tmod_nonneg b ha
      · simp [Int.tmod_eq_zero_of_dvd hd]
    · intro hnn
      by_cases ha : 0 ≤ a
      · exact Or.inl ha
      · right
        apply Classical.byContradiction
        intro hd
        have hsgn := Int.sign_tmod a b
        rw [if_neg hd] at hsgn
        have hneg : a < 0 := by omega
        rw [Int.sign_eq_neg_one_of_neg hneg] at hsgn
        have ht : a.tmod b < 0 := by
          apply Classical.byContradiction
          intro hge
          have hge0 : 0 ≤ a.tmod b := by omega
          by_cases hz : a.tmod b = 0
          · rw [hz] at hsgn; simp at hsgn
          · have hpos : 0 < a.tmod b := by omega
            rw [Int.sign_eq_one_of_pos hpos] at hsgn; simp at hsgn
        omega
  rw [Int.ediv_eq_tdiv]
  by_cases hnn : 0 ≤ a.tmod b
  · rw [if_neg (by omega), if_pos (hcorr0.mpr hnn)]
    simp
  · rw [if_pos (by omega)]
    have ha : ¬ 0 ≤ a := fun ha0 => hnn (Int.tmod_nonneg b ha0)
    have hd : ¬ b ∣ a := fun hdvd => hnn (by simp [Int.tmod_eq_zero_of_dvd hdvd])
    by_cases hb0 : 0 < b
    · rw [if_pos hb0, Int.sign_eq_one_of_pos hb0]
      simp [ha, hd]
    · have hlt : b < 0 := by omega
      rw [if_neg hb0, Int.sign_eq_neg_one_of_neg hlt]
      simp [ha, hd]

/-- Lean's `Int.emod` as Go's truncated remainder corrected to Euclid, for a nonzero divisor. -/
theorem tmod_fix_eq_emod (a b : Int) (hb : b ≠ 0) :
    (if goRem a b < 0 then (if 0 < b then goRem a b + b else goRem a b - b) else goRem a b)
      = a % b := by
  unfold goRem
  have hcorr0 : (0 ≤ a ∨ b ∣ a) ↔ 0 ≤ a.tmod b := by
    constructor
    · intro h
      rcases h with ha | hd
      · exact Int.tmod_nonneg b ha
      · simp [Int.tmod_eq_zero_of_dvd hd]
    · intro hnn
      by_cases ha : 0 ≤ a
      · exact Or.inl ha
      · right
        apply Classical.byContradiction
        intro hd
        have hsgn := Int.sign_tmod a b
        rw [if_neg hd] at hsgn
        have hneg : a < 0 := by omega
        rw [Int.sign_eq_neg_one_of_neg hneg] at hsgn
        have ht : a.tmod b < 0 := by
          apply Classical.byContradiction
          intro hge
          have hge0 : 0 ≤ a.tmod b := by omega
          by_cases hz : a.tmod b = 0
          · rw [hz] at hsgn; simp at hsgn
          · have hpos : 0 < a.tmod b := by omega
            rw [Int.sign_eq_one_of_pos hpos] at hsgn; simp at hsgn
        omega
  rw [Int.emod_eq_tmod]
  by_cases hnn : 0 ≤ a.tmod b
  · rw [if_neg (by omega), if_pos (hcorr0.mpr hnn)]
    simp
  · rw [if_pos (by omega)]
    have ha : ¬ 0 ≤ a := fun ha0 => hnn (Int.tmod_nonneg b ha0)
    have hd : ¬ b ∣ a := fun hdvd => hnn (by simp [Int.tmod_eq_zero_of_dvd hdvd])
    by_cases hb0 : 0 < b
    · have hna : (b.natAbs : Int) = b := Int.natAbs_of_nonneg (by omega)
      rw [if_pos hb0]
      simp [ha, hd, hna]
    · have hlt : b < 0 := by omega
      have hna : (b.natAbs : Int) = -b := Int.ofNat_natAbs_of_nonpos (by omega)
      rw [if_neg hb0]
      simp [ha, hd, hna]
      omega

/-- The branch structure of `Int.Div` on the fast path is Lean's `/`. -/
theorem intDiv_fast_eq (A B : Int) (hB : B ≠ 0) :
    (if goRem A B < 0 then
        (if 0 < B then (⟨goQuo A B - 1, none⟩ : GoInt) else ⟨goQuo A B + 1, none⟩)
      else ⟨goQuo A B, none⟩) = ⟨A / B, none⟩ := by
  rw [← tdiv_fix_eq_ediv A B hB]
  split <;> (try split) <;> (try split) <;> rfl

theorem intMod_fast_eq (A B : Int) (hB : B ≠ 0) :
    (if goRem A B < 0 then
        (if 0 < B then (⟨goRem A B + B, none⟩ : GoInt) else ⟨goRem A B - B, none⟩)
      else ⟨goRem A B, none⟩) = ⟨A % B, none⟩ := by
  rw [← tmod_fix_eq_emod A B hB]
  split <;> (try split) <;> (try split) <;> rfl

/-- The Euclidean quotient lies in int64 unless it is the one overflowing
case, MinInt64 / -1, which Go's guard excludes. -/
theorem ediv_range (A B : Int) (hA1 : -2 ^ 63 ≤ A) (hA2 : A < 2 ^ 63) (hB : B ≠ 0)
    (hne : ¬(A = -2 ^ 63 ∧ B = -1)) : -2 ^ 63 ≤ A / B ∧ A / B < 2 ^ 63 := by
  have hn := Int.natAbs_ediv A B
  by_cases hb1 : B.natAbs = 1
  · have hBcase : B = 1 ∨ B = -1 := by omega
    rcases hBcase with hB1 | hB1
    · subst hB1; rw [Int.ediv_one]; omega
    · subst hB1
      rw [Int.ediv_neg, Int.ediv_one]
      omega
  · have hb2 : 2 ≤ B.natAbs := by omega
    have hdiv : A.natAbs / B.natAbs ≤ A.natAbs / 2 := Nat.div_le_div_left hb2 (by decide)
    have hA : A.natAbs ≤ 2 ^ 63 := by omega
    have hq : (A / B).natAbs ≤ 2 ^ 62 + 1 := by
      rw [hn]; split <;> omega
    omega

/-- Lean's `Int.mul` sign rule, in natural-number magnitudes. -/
theorem mul_sign (A B : Int) :
    A * B = (if (decide (A < 0)) = (decide (B < 0))
      then ((A.natAbs * B.natAbs : Nat) : Int) else -((A.natAbs * B.natAbs : Nat) : Int)) := by
  by_cases hA : A < 0 <;> by_cases hB : B < 0
  · rw [if_pos (by simp [hA, hB]), Int.natCast_mul,
      Int.ofNat_natAbs_of_nonpos (by omega : A ≤ 0), Int.ofNat_natAbs_of_nonpos (by omega : B ≤ 0), Int.neg_mul_neg]
  · rw [if_neg (by simp [hA, hB]), Int.natCast_mul,
      Int.ofNat_natAbs_of_nonpos (by omega : A ≤ 0), Int.natAbs_of_nonneg (by omega : 0 ≤ B),
      Int.neg_mul, Int.neg_neg]
  · rw [if_neg (by simp [hA, hB]), Int.natCast_mul,
      Int.natAbs_of_nonneg (by omega : 0 ≤ A), Int.ofNat_natAbs_of_nonpos (by omega : B ≤ 0),
      Int.mul_neg, Int.neg_neg]
  · rw [if_pos (by simp [hA, hB]), Int.natCast_mul,
      Int.natAbs_of_nonneg (by omega : 0 ≤ A), Int.natAbs_of_nonneg (by omega : 0 ≤ B)]

theorem absU_eq (x : Int) : absU x = x.natAbs := by
  unfold absU; split <;> omega

theorem intMul_correct (a b : GoInt) (ha : a.Ok) (hb : b.Ok) :
    (intMul a b).Ok ∧ (intMul a b).val = a.val * b.val := by
  unfold intMul
  by_cases h : a.big = none ∧ b.big = none ∧ a.small ≠ -2 ^ 63 ∧ b.small ≠ -2 ^ 63
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have ha' := (ok_none_int h1).mp ha
    have hb' := (ok_none_int h2).mp hb
    have hv1 := val_none_int h1
    have hv2 := val_none_int h2
    rw [if_pos ⟨h1, h2, h3, h4⟩]
    rw [absU_eq, absU_eq]
    simp only [bitsMul64]
    by_cases hf : a.small.natAbs * b.small.natAbs / 2 ^ 64 = 0 ∧
        a.small.natAbs * b.small.natAbs % 2 ^ 64 ≤ 2 ^ 63 - 1
    · simp only [hf, and_self, true_and, ↓reduceIte]
      have hsm := mul_sign a.small b.small
      generalize a.small.natAbs * b.small.natAbs = P at hf hsm ⊢
      have hmodP : P % 2 ^ 64 = P := by omega
      have hP : P < 2 ^ 63 := by omega
      rw [hmodP]
      by_cases hs : decide (a.small < 0) = decide (b.small < 0)
      · rw [if_pos hs] at hsm
        rw [if_pos hs]
        exact ⟨ok_mk_int ⟨by omega, by omega⟩, by rw [val_mk_int, hv1, hv2]; exact hsm.symm⟩
      · rw [if_neg hs] at hsm
        rw [if_neg hs]
        exact ⟨ok_mk_int ⟨by omega, by omega⟩, by rw [val_mk_int, hv1, hv2]; exact hsm.symm⟩
    · simp only [hf, and_self, true_and, ↓reduceIte]
      exact intOwned_spec _
  · rw [if_neg h]
    exact intOwned_spec _

theorem big_ok_int {a : GoInt} (ha : a.Ok) {k : Int} (hk : a.big = some k) :
    (k < -2 ^ 63 ∨ 2 ^ 63 ≤ k) ∧ a.small = if 0 < k then 1 else -1 := by
  unfold GoInt.Ok at ha; rw [hk] at ha; exact ha

theorem intIsZero_iff {b : GoInt} (hb : b.Ok) : intIsZero b = true ↔ b.val = 0 := by
  unfold intIsZero
  cases hbb : b.big with
  | none =>
    rw [val_none_int hbb]
    simp [hbb]
  | some k =>
    have hk := (big_ok_int hb hbb).1
    rw [val_some_int hbb]
    simp [hbb]
    omega

/-- Lean's primitive `Int.div` (`/`): Euclidean, 0 for a zero divisor. -/
theorem intDiv_correct (a b : GoInt) (ha : a.Ok) (hb : b.Ok) :
    (intDiv a b).Ok ∧ (intDiv a b).val = a.val / b.val := by
  unfold intDiv
  by_cases hz : intIsZero b = true
  · rw [if_pos hz]
    have hv : b.val = 0 := (intIsZero_iff hb).mp hz
    rw [hv, Int.ediv_zero]
    exact ⟨ok_mk_int ⟨by omega, by omega⟩, rfl⟩
  · rw [if_neg hz]
    by_cases hc : a.big = none ∧ b.big = none ∧ ¬(a.small = -2 ^ 63 ∧ b.small = -1)
    · obtain ⟨h1, h2, h3⟩ := hc
      have ha' := (ok_none_int h1).mp ha
      have hb' := (ok_none_int h2).mp hb
      have hv1 := val_none_int h1
      have hv2 := val_none_int h2
      have hB0 : b.small ≠ 0 := by
        intro h0
        apply hz
        unfold intIsZero
        simp [h2, h0]
      rw [if_pos ⟨h1, h2, h3⟩, intDiv_fast_eq a.small b.small hB0]
      exact ⟨ok_mk_int (ediv_range a.small b.small ha'.1 ha'.2 hB0 h3),
        by rw [val_mk_int, hv1, hv2]⟩
    · rw [if_neg hc]
      exact intOwned_spec _

theorem emod_range (A B : Int) (hB : B ≠ 0) (hB1 : -2 ^ 63 ≤ B) (hB2 : B < 2 ^ 63) :
    -2 ^ 63 ≤ A % B ∧ A % B < 2 ^ 63 := by
  have h0 := Int.emod_nonneg A hB
  refine ⟨by omega, ?_⟩
  by_cases hp : 0 < B
  · have := Int.emod_lt_of_pos A hp
    omega
  · have hn : 0 < -B := by omega
    have := Int.emod_lt_of_pos A hn
    rw [Int.emod_neg] at this
    omega

/-- Lean's primitive `Int.emod` (`%`): Euclidean, the dividend for a zero divisor. -/
theorem intMod_correct (a b : GoInt) (ha : a.Ok) (hb : b.Ok) :
    (intMod a b).Ok ∧ (intMod a b).val = a.val % b.val := by
  unfold intMod
  by_cases hz : intIsZero b = true
  · rw [if_pos hz]
    have hv : b.val = 0 := (intIsZero_iff hb).mp hz
    rw [hv, Int.emod_zero]
    exact ⟨ha, rfl⟩
  · rw [if_neg hz]
    by_cases hc : a.big = none ∧ b.big = none ∧ b.small ≠ -1
    · obtain ⟨h1, h2, h3⟩ := hc
      have ha' := (ok_none_int h1).mp ha
      have hb' := (ok_none_int h2).mp hb
      have hv1 := val_none_int h1
      have hv2 := val_none_int h2
      have hB0 : b.small ≠ 0 := by
        intro h0
        apply hz
        unfold intIsZero
        simp [h2, h0]
      rw [if_pos ⟨h1, h2, h3⟩, intMod_fast_eq a.small b.small hB0]
      exact ⟨ok_mk_int (emod_range a.small b.small hB0 hb'.1 hb'.2),
        by rw [val_mk_int, hv1, hv2]⟩
    · rw [if_neg hc]
      exact intOwned_spec _

theorem intCmp_correct (a b : GoInt) :
    intCmp a b = if a.val < b.val then -1 else if a.val > b.val then 1 else 0 := by
  unfold intCmp bigCmp GoInt.view
  by_cases h : a.big = none ∧ b.big = none
  · rw [if_pos h, val_none_int h.1, val_none_int h.2]
    all_goals (repeat' split)
    all_goals first | rfl | omega
  · rw [if_neg h]
    all_goals (repeat' split)
    all_goals first | rfl | omega

theorem intNatAbs_correct (a : GoInt) (ha : a.Ok) :
    (intNatAbs a).Ok ∧ (intNatAbs a).val = a.val.natAbs := by
  unfold intNatAbs
  by_cases h : a.big = none
  · rw [if_pos h]
    have ha' := (ok_none_int h).mp ha
    have hv := val_none_int h
    rw [absU_eq]
    exact ⟨ok_mk_none (by omega), by rw [val_mk_none, hv]⟩
  · rw [if_neg h]
    by_cases hlt : a.view.natAbs < 2 ^ 64
    · rw [if_pos hlt]
      exact ⟨ok_mk_none hlt, by rw [val_mk_none]; rfl⟩
    · rw [if_neg hlt]
      exact ⟨⟨by omega, rfl⟩, rfl⟩

/-- Lean's primitive `Int.toNat`. -/
theorem intToNat_correct (a : GoInt) (ha : a.Ok) :
    (intToNat a).Ok ∧ (intToNat a).val = a.val.toNat := by
  unfold intToNat
  by_cases hneg : a.small < 0
  · rw [if_pos hneg]
    have hvn : a.val < 0 := by
      cases hb : a.big with
      | none => rw [val_none_int hb]; exact hneg
      | some k =>
        have hk := big_ok_int ha hb
        rw [val_some_int hb]
        have hsm := hk.2
        by_cases hk0 : 0 < k
        · rw [if_pos hk0] at hsm; omega
        · omega
    exact ⟨ok_mk_none (by decide), by rw [val_mk_none]; omega⟩
  · rw [if_neg hneg]
    have hnn : 0 ≤ a.val := by
      cases hb : a.big with
      | none => rw [val_none_int hb]; omega
      | some k =>
        have hk := big_ok_int ha hb
        rw [val_some_int hb]
        have hsm := hk.2
        by_cases hk0 : 0 < k
        · omega
        · rw [if_neg hk0] at hsm; omega
    obtain ⟨h1, h2⟩ := intNatAbs_correct a ha
    refine ⟨h1, ?_⟩
    rw [h2]
    omega

/-- Lean's primitive `Int.ofNat` (the coercion). -/
theorem natToInt_correct (n : GoNat) (hn : n.Ok) :
    (natToInt n).Ok ∧ (natToInt n).val = (n.val : Int) := by
  unfold natToInt
  cases hb : n.big with
  | some m =>
    have hm := big_val_ge hn hb
    have hv : n.val = m := by unfold GoNat.val; rw [hb]; rfl
    dsimp only
    rw [hv]
    refine ⟨⟨Or.inr (by omega), ?_⟩, rfl⟩
    rw [if_pos (show (0 : Int) < (m : Int) by omega)]
  | none =>
    have hsn : n.small < 2 ^ 64 := (ok_none_nat hb).mp hn
    have hv := val_none_nat hb
    rw [hv]
    by_cases hle : n.small ≤ 2 ^ 63 - 1
    · rw [if_pos hle]
      exact ⟨ok_mk_int ⟨by omega, by omega⟩, rfl⟩
    · rw [if_neg hle]
      dsimp only
      exact ⟨⟨Or.inr (by omega), by rw [if_pos (show (0 : Int) < (n.small : Int) by omega)]⟩, rfl⟩

/-! ## Nat shifts: the proofs -/

theorem natShl_correct (n m : GoNat) (hn : n.Ok) (hm0 : m.big = none)
    (hms : m.small ≤ 2 ^ 32 - 1) (r : GoNat) (h : natShl n m = some r) :
    r.Ok ∧ r.val = n.val * 2 ^ m.val := by
  unfold natShl at h
  have hvm := val_none_nat hm0
  split at h
  · rename_i hz
    have hr := Option.some.inj h
    subst hr
    have hv0 : n.val = 0 := (natIsZero_iff hn).mp hz
    exact ⟨hn, by rw [hv0, Nat.zero_mul]⟩
  · split at h
    · cases h
    · split at h
      · rename_i hf
        have hr := Option.some.inj h
        subst hr
        obtain ⟨hn0, hsm, hdiv⟩ := hf
        have hsn : n.small < 2 ^ 64 := (ok_none_nat hn0).mp hn
        have hvn := val_none_nat hn0
        have hlt1 : n.small < 2 ^ (64 - m.small) := by
          apply Nat.lt_of_not_le
          intro hc
          have hpos := Nat.div_pos hc (Nat.two_pow_pos _)
          rw [hdiv] at hpos
          exact Nat.lt_irrefl 0 hpos
        have hk : 2 ^ (64 - m.small) * 2 ^ m.small = 2 ^ 64 := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (by omega : m.small ≤ 64)]
        have hprod : n.small * 2 ^ m.small < 2 ^ 64 := by
          rw [← hk]
          exact Nat.mul_lt_mul_of_pos_right hlt1 (Nat.two_pow_pos _)
        exact ⟨ok_mk_none hprod, by rw [val_mk_none, hvn, hvm]⟩
      · have hr := Option.some.inj h
        subst hr
        have e : bigShl n.view m.small = ((n.val * 2 ^ m.val : Nat) : Int) := by
          unfold bigShl GoNat.view
          rw [hvm]
          push_cast
          rfl
        rw [e, natOwned_nat]
        exact natOf_spec _

/-- A natural below 2^j whenever its bit length (`bigBitLen`) is at most j. -/
theorem lt_pow_of_bigBitLen {x j : Nat} (h : bigBitLen x ≤ j) : x < 2 ^ j := by
  unfold bigBitLen at h
  by_cases hx : x = 0
  · subst hx; exact Nat.two_pow_pos j
  · rw [if_neg hx] at h
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) h)

/-- rt.go:549 `Shr` is Lean's `n >>> m` = `n / 2^m`, for every input. The only
hypothesis is H-size: a big value's bit length is below 2^63 (`BitLen` is an
int), which holds for every value a Go program can hold. -/
theorem natShr_correct (n m : GoNat) (hn : n.Ok) (hm : m.Ok)
    (hsz : n.big ≠ none → bigBitLen n.val < 2 ^ 63) :
    (natShr n m).Ok ∧ (natShr n m).val = n.val / 2 ^ m.val := by
  unfold natShr
  -- a big m is at least 2^64
  have hbig : m.big ≠ none → 2 ^ 64 ≤ m.val := by
    intro h
    cases hb : m.big with
    | none => exact absurd hb h
    | some k =>
      have hv : m.val = k := by unfold GoNat.val; rw [hb]; rfl
      rw [hv]; exact big_val_ge hm hb
  by_cases hn0 : n.big = none
  · rw [if_pos hn0]
    have hsn : n.small < 2 ^ 64 := (ok_none_nat hn0).mp hn
    by_cases hk : m.big ≠ none ∨ 64 ≤ m.small
    · rw [if_pos hk]
      have hmv : 64 ≤ m.val := by
        by_cases hmn : m.big = none
        · rw [val_none_nat hmn]
          rcases hk with h | h
          · exact absurd hmn h
          · exact h
        · have := hbig hmn; omega
      have h64 : 2 ^ 64 ≤ 2 ^ m.val := Nat.pow_le_pow_right (by decide) hmv
      have hlt : n.val < 2 ^ m.val := by
        rw [val_none_nat hn0]
        exact Nat.lt_of_lt_of_le hsn h64
      exact ⟨ok_mk_none (by decide), by rw [val_mk_none, Nat.div_eq_of_lt hlt]⟩
    · rw [if_neg hk]
      have hmn : m.big = none := Classical.byContradiction fun h => hk (Or.inl h)
      have hmv := val_none_nat hmn
      have hvn := val_none_nat hn0
      have hsn' : n.small < 2 ^ 64 := hsn
      exact ⟨ok_mk_none (Nat.lt_of_le_of_lt (Nat.div_le_self n.small (2 ^ m.small)) hsn'),
        by rw [val_mk_none, hvn, hmv]⟩
  · rw [if_neg hn0]
    have hsz' := hsz hn0
    by_cases hk : m.big ≠ none ∨ bigBitLen n.val ≤ m.small
    · rw [if_pos hk]
      have hbl : bigBitLen n.val ≤ m.val := by
        by_cases hmn : m.big = none
        · rw [val_none_nat hmn]
          rcases hk with h | h
          · exact absurd hmn h
          · exact h
        · have := hbig hmn; omega
      exact ⟨ok_mk_none (by decide),
        by rw [val_mk_none, Nat.div_eq_of_lt (lt_pow_of_bigBitLen hbl)]⟩
    · rw [if_neg hk]
      have hmn : m.big = none := Classical.byContradiction fun h => hk (Or.inl h)
      have e : bigRsh n.view m.small = ((n.val / 2 ^ m.small : Nat) : Int) := by
        unfold bigRsh GoNat.view
        push_cast
        rfl
      rw [val_none_nat hmn, e, natOwned_nat]
      exact natOf_spec _

/-! ## Fixed width (rt.go:834-868) and int64 conversions (rt.go:892-904) -/

/-- rt.go:415 `Low64`: the value modulo 2^64 (for a big Nat, the low word of its magnitude). -/
/- source: runtime/go/rt/rt.go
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
-/
def natLow64 (n : GoNat) : Nat := if n.big = none then n.small else n.val % 2 ^ 64

/-- rt.go:834 `UDiv[T Unsigned]` at any width: 0 when b is 0. -/
/- source: runtime/go/rt/rt.go
func UDiv[T Unsigned](a, b T) T {
	if b == 0 {
		return 0
	}
	return a / b
}
-/
def uDiv (a b : Int) : Int := if b = 0 then 0 else goQuo a b

/-- rt.go:842 `UMod[T Unsigned]` at any width: a when b is 0. -/
/- source: runtime/go/rt/rt.go
func UMod[T Unsigned](a, b T) T {
	if b == 0 {
		return a
	}
	return a % b
}
-/
def uMod (a b : Int) : Int := if b = 0 then a else goRem a b

/-- rt.go:854 `SDiv[T Signed]` at int64: 0 when b is 0; overflow wraps (MinInt64 / -1). -/
/- source: runtime/go/rt/rt.go
func SDiv[T Signed](a, b T) T {
	if b == 0 {
		return 0
	}
	return a / b
}
-/
def sDiv (a b : Int) : Int := if b = 0 then 0 else wrap64 (goQuo a b)

/-- rt.go:863 `SMod[T Signed]` at int64: a when b is 0. -/
/- source: runtime/go/rt/rt.go
func SMod[T Signed](a, b T) T {
	if b == 0 {
		return a
	}
	return a % b
}
-/
def sMod (a b : Int) : Int := if b = 0 then a else goRem a b

/-- rt.go:892 `SintOfNat[T Signed]` at int64: the natural's low 64 bits, reinterpreted. -/
/- source: runtime/go/rt/rt.go
func SintOfNat[T Signed](n Nat) T { return T(n.Low64()) }
-/
def sintOfNat64 (n : GoNat) : Int := wrap64 (natLow64 n)

/-- rt.go:898 `SintOfInt[T Signed]` at int64: the integer modulo 2^64, reinterpreted. -/
/- source: runtime/go/rt/rt.go
func SintOfInt[T Signed](i Int) T {
	m := big.NewInt(1)
	m.Lsh(m, 64)
	z := i.Big()
	z.Mod(z, m)
	return T(z.Uint64())
}
-/
def sintOfInt64 (i : GoInt) : Int := wrap64 (bigMod i.view (2 ^ 64))

theorem wrap64_mod (x : Int) : wrap64 (x % 2 ^ 64) = wrap64 x := by
  unfold wrap64; omega

theorem natLow64_eq {n : GoNat} (hn : n.Ok) : natLow64 n = n.val % 2 ^ 64 := by
  unfold natLow64
  by_cases h : n.big = none
  · rw [if_pos h, val_none_nat h]
    have := (ok_none_nat h).mp hn
    exact (Nat.mod_eq_of_lt this).symm
  · rw [if_neg h]

/-- Lean's `Nat.toUInt64`/`UInt64.ofNat` read as a uint64, here `UInt64.toNat` is the value. -/
theorem uDiv_correct (w : Nat) (a b : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    uDiv a b = (((BitVec.ofNat w a) / (BitVec.ofNat w b)).toNat : Int) := by
  unfold uDiv goQuo
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases hb0 : b = 0
  · subst hb0
    simp
  · rw [if_neg (by exact_mod_cast hb0)]
    exact (Int.ofNat_tdiv _ _).symm

theorem uMod_correct (w : Nat) (a b : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    uMod a b = (((BitVec.ofNat w a) % (BitVec.ofNat w b)).toNat : Int) := by
  unfold uMod goRem
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases hb0 : b = 0
  · subst hb0
    simp
  · rw [if_neg (by exact_mod_cast hb0)]
    exact (Int.ofNat_tmod _ _).symm

/-- The int64 division of Lean (`Int64.div`, Go's truncating `/` with wrap) on
in-range operands. -/
theorem sDiv_correct (a b : Int) (ha : -2 ^ 63 ≤ a ∧ a < 2 ^ 63)
    (hb : -2 ^ 63 ≤ b ∧ b < 2 ^ 63) :
    sDiv a b = (Int64.ofInt a / Int64.ofInt b).toInt := by
  unfold sDiv
  rw [Int64.toInt_div, Int64.toInt_ofInt, Int64.toInt_ofInt]
  have ea : a.bmod Int64.size = a := by
    show a.bmod (2 ^ 64) = a
    rw [← wrap64_eq_bmod]; exact wrap64_eq_self ha.1 ha.2
  have eb : b.bmod Int64.size = b := by
    show b.bmod (2 ^ 64) = b
    rw [← wrap64_eq_bmod]; exact wrap64_eq_self hb.1 hb.2
  rw [ea, eb, ← wrap64_eq_bmod]
  by_cases hb0 : b = 0
  · subst hb0
    rw [if_pos rfl, Int.tdiv_zero]
    unfold wrap64
    decide
  · rw [if_neg hb0]; rfl

theorem sMod_correct (a b : Int) (ha : -2 ^ 63 ≤ a ∧ a < 2 ^ 63)
    (hb : -2 ^ 63 ≤ b ∧ b < 2 ^ 63) :
    sMod a b = (Int64.ofInt a % Int64.ofInt b).toInt := by
  unfold sMod
  rw [Int64.toInt_mod, Int64.toInt_ofInt, Int64.toInt_ofInt]
  have ea : a.bmod Int64.size = a := by
    show a.bmod (2 ^ 64) = a
    rw [← wrap64_eq_bmod]; exact wrap64_eq_self ha.1 ha.2
  have eb : b.bmod Int64.size = b := by
    show b.bmod (2 ^ 64) = b
    rw [← wrap64_eq_bmod]; exact wrap64_eq_self hb.1 hb.2
  rw [ea, eb]
  by_cases hb0 : b = 0
  · subst hb0; simp [goRem]
  · rw [if_neg hb0]; rfl

/-- The int64 conversion from a Nat is Lean's `Int64.ofNat`, read as an int. -/
theorem sintOfNat64_correct (n : GoNat) (hn : n.Ok) :
    sintOfNat64 n = (BitVec.ofInt 64 (n.val : Int)).toInt := by
  unfold sintOfNat64
  rw [natLow64_eq hn, BitVec.toInt_ofInt, ← wrap64_eq_bmod]
  unfold wrap64
  omega

/-- The int64 conversion from an Int is Lean's `Int64.ofInt`. -/
theorem sintOfInt64_correct (i : GoInt) :
    sintOfInt64 i = (BitVec.ofInt 64 i.val).toInt := by
  unfold sintOfInt64 bigMod GoInt.view
  rw [BitVec.toInt_ofInt, ← wrap64_eq_bmod, wrap64_mod]

end RuntimeGo
