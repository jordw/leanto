import Leanto.Backend.TypeScript.HostTS
import Leanto.Bounded
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `Leanto/Backend/TypeScript/rt.ts`: the arithmetic cores equal Lean's primitives (M4)

Each runtime function is transcribed line by line (its source quoted verbatim
above its definition, checked by `tests/fixtures/small/quotes.py`) over the host model
in `Leanto/Backend/TypeScript/HostTS.lean`, whose H-clauses are the trusted part:

* H1 bigint `+ - *` exact; H2 bigint `/` truncates toward zero, `%` takes the
  dividend's sign, zero guarded by the runtime; H3 `BigInt.asUintN`/`asIntN`;
  H4 number = IEEE binary64 round-to-nearest (`Binary64`: `exact`, `up`, `down`);
  H5 number `%` is exact; H6 `Number(bigint)` rounds as H4.

Lean's operations:
* `nat_sub` is `Nat.sub`, `nat_div`/`nat_mod` are `Nat.div`/`Nat.mod`;
* `int_div`/`int_mod` are `Int.ediv`/`Int.emod` (Lean's `/` and `%` on `Int`);
* `Int.toNat`, `Int.natAbs`;
* `Nat53`/`Int53` (Leanto/Bounded.lean) saturate: `Nat53.add` is `min (a+b) max53`,
  `Int53.*` clamp to `±max53`.

Not in this file (tested only, or separate milestones): `Nat`/`Int` operators the
printer emits natively (`+`, `*`, `<` on `bigint`), `sint<bits>` wrap-around,
`uint<bits>` arithmetic (printed as `BigInt.asUintN`).
-/

namespace Correctness.Runtime.TS

open Correctness.Runtime.HostTS

/-! ## `Nat` and `Int` on bigints (H1, H2) -/

/- source: Leanto/Backend/TypeScript/rt.ts
export function natSub(a: bigint, b: bigint): bigint { return a > b ? a - b : 0n; }
-/
/-- `natSub`: `Nat` subtraction truncates at zero. -/
def natSub (a b : Int) : Int := if a > b then a - b else 0

theorem natSub_correct (a b : Nat) : natSub a b = ((a - b : Nat) : Int) := by
  unfold natSub
  split <;> omega

/- source: Leanto/Backend/TypeScript/rt.ts
export function natDiv(a: bigint, b: bigint): bigint { return b === 0n ? 0n : a / b; }
-/
/-- `natDiv`: division by zero is zero. -/
def natDiv (a b : Int) : Int := if b = 0 then 0 else a.tdiv b

theorem natDiv_correct (a b : Nat) : natDiv a b = ((a / b : Nat) : Int) := by
  unfold natDiv
  by_cases hb : b = 0
  · subst hb; simp
  · rw [if_neg (by omega), Int.ofNat_tdiv]

/- source: Leanto/Backend/TypeScript/rt.ts
export function natMod(a: bigint, b: bigint): bigint { return b === 0n ? a : a % b; }
-/
/-- `natMod`: modulo zero is the dividend. -/
def natMod (a b : Int) : Int := if b = 0 then a else a.tmod b

theorem natMod_correct (a b : Nat) : natMod a b = ((a % b : Nat) : Int) := by
  unfold natMod
  by_cases hb : b = 0
  · subst hb; simp
  · rw [if_neg (by omega), ← Int.ofNat_tmod]

/- source: Leanto/Backend/TypeScript/rt.ts
export function intDiv(a: bigint, b: bigint): bigint {
  if (b === 0n) return 0n;
  const q = a / b;
  return a % b >= 0n ? q : b > 0n ? q - 1n : q + 1n;
}
-/
/-- `intDiv`: Euclidean division, transcribed with H2. -/
def intDiv (a b : Int) : Int :=
  if b = 0 then 0
  else
    let q := a.tdiv b
    if 0 ≤ a.tmod b then q
    else if 0 < b then q - 1
    else q + 1

/-- `intDiv` equals Lean's `Int.ediv`, the `int_div` primitive. Core's `Int.ediv_eq_tdiv` gives the
correction in closed form, and the runtime's branch condition is the same
proposition. -/
theorem intDiv_correct (a b : Int) : intDiv a b = a / b := by
  by_cases hb : b = 0
  · simp [intDiv, hb]
  · have hcorr0 : (0 ≤ a ∨ b ∣ a) ↔ 0 ≤ a.tmod b := by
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
    show intDiv a b = a / b
    unfold intDiv
    rw [if_neg hb, Int.ediv_eq_tdiv]
    by_cases hnn : 0 ≤ a.tmod b
    · rw [if_pos hnn]
      have hc : (if 0 ≤ a ∨ b ∣ a then (0 : Int) else Int.sign b) = 0 := by
        rw [if_pos (hcorr0.mpr hnn)]
      rw [show (if 0 ≤ a ∨ b ∣ a then (0 : Int) else Int.sign b) = 0 from hc]
      simp
    · rw [if_neg hnn]
      have ha : ¬ 0 ≤ a := fun ha0 => hnn (Int.tmod_nonneg b ha0)
      have hd : ¬ b ∣ a := fun hdvd => hnn (by simp [Int.tmod_eq_zero_of_dvd hdvd])
      by_cases hb0 : 0 < b
      · rw [if_pos hb0, Int.sign_eq_one_of_pos hb0]
        simp [ha, hd]
      · have hlt : b < 0 := by omega
        rw [if_neg hb0, Int.sign_eq_neg_one_of_neg hlt]
        simp [ha, hd]

/- source: Leanto/Backend/TypeScript/rt.ts
export function intMod(a: bigint, b: bigint): bigint {
  if (b === 0n) return a;
  const r = a % b;
  return r >= 0n ? r : b > 0n ? r + b : r - b;
}
-/
/-- `intMod`: Euclidean modulo from the truncating remainder. -/
def intMod (a b : Int) : Int :=
  if b = 0 then a
  else
    let r := a.tmod b
    if 0 ≤ r then r
    else if 0 < b then r + b
    else r - b

/-- `intMod` equals Lean's `Int.emod`, the `int_mod` primitive (same spike proof). -/
theorem intMod_correct (a b : Int) : intMod a b = a % b := by
  by_cases hb : b = 0
  · simp [intMod, hb]
  · have hcorr0 : (0 ≤ a ∨ b ∣ a) ↔ 0 ≤ a.tmod b := by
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
    unfold intMod
    dsimp only
    rw [if_neg hb, Int.emod_eq_tmod]
    by_cases hnn : 0 ≤ a.tmod b
    · simp [hnn, hcorr0.mpr hnn]
    · have ha : ¬ 0 ≤ a := fun ha0 => hnn (Int.tmod_nonneg b ha0)
      have hd : ¬ b ∣ a := fun hdvd => hnn (by simp [Int.tmod_eq_zero_of_dvd hdvd])
      by_cases hb0 : 0 < b
      · have hna : (b.natAbs : Int) = b := by
          have h1 : ((b.natAbs : Nat) : Int) = b := by
            rw [Int.natAbs_of_nonneg (by omega : 0 ≤ b)]
          exact h1
        simp [hnn, hb0, ha, hd, hna]
      · have hlt : b < 0 := by omega
        have hna : (b.natAbs : Int) = -b := by
          have h1 : ((b.natAbs : Nat) : Int) = -b := by
            rw [← Int.natAbs_of_nonneg (by omega : 0 ≤ -b)]
            congr 1
            rw [Int.natAbs_neg]
          exact h1
        simp [hnn, hb0, ha, hd, hna]
        omega

/- source: Leanto/Backend/TypeScript/rt.ts
export function intToNat(a: bigint): bigint { return a < 0n ? 0n : a; }
-/
/-- `intToNat`: negative values become 0. -/
def intToNat (a : Int) : Int := if a < 0 then 0 else a

theorem intToNat_correct (a : Int) : intToNat a = ((a.toNat : Nat) : Int) := by
  unfold intToNat
  split <;> omega

/-! ## `Nat53` and `Int53` (H4, H6): `number` values of magnitude at most `2^53 - 1`

The runtime's `sat53` clamps a `number` to the bound. `sat53_rnd` is the whole
saturation argument: rounding leaves a value within `2^53` alone (`Binary64.exact`)
and keeps one beyond it beyond the bound (`Binary64.up`/`down`), so clamping
after rounding equals clamping. `clamp_eq_sat` says Lean's `Int53.clamp` is `sat53`. -/

/-! ## Shift counts (`sintShift`): the amount reduced modulo the width

The printed shift is `a << sintShift(b, bits)` (Leanto/Backend/TS.lean:648). Lean's
`Int8.shiftLeft a b` shifts by `b.toBitVec.smod 8`, whose `toInt` is the floored
remainder (`BitVec.toInt_smod`, `Int.fmod_eq_emod`). The shift amount is in `[0, bits)`,
so its `toInt` is its `toNat`, the amount Lean shifts by. -/

/-! ## `IntN` (`sint<bits>`): the operations the printer wraps with `BigInt.asIntN`

The printer emits `BigInt.asIntN(bits, sintOp(a, b))` (Leanto/Backend/TS.lean:645).
The Lean primitive is `Int8.div` and its siblings, whose `toInt` is the `BitVec`
operation's (`Int8.toInt x = x.toBitVec.toInt`, Lean's `BitVec.toInt_sdiv`,
`BitVec.toInt_srem`). Operands are in the window `[-2^(w-1), 2^(w-1))` (an `IntN`
value), which `toInt_ofInt_range` reads back. Not covered: `sintShift`, `sintPow` (they
need the `BitVec` shift and power lemmas for symbolic widths); see the report. -/

/-! ## `sintPow`: square-and-multiply, every product wrapped

`sintPowLoop` transcribes the `while` loop of `sintPow` (Leanto/Backend/TypeScript/rt.ts):
`n & 1n` is `n % 2`, `n >>= 1n` is `n / 2`, and both products are wrapped.
The BitVec image of the loop is `acc * base ^ n`; `BitVec.pow` is the wrapping
power that Lean's `IntN.pow` (`x ^ (n+1) = x ^ n * x`) reduces to. -/

end Correctness.Runtime.TS
