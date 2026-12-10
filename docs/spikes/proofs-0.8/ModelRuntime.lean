/-
# Stage 3 spike (one worked example): TS runtime arithmetic over a JS BigInt model

Model of the host (ECMAScript BigInt), stated as Lean definitions on `Int`.
Every `js*` definition below is a *trusted assumption about the host*;
the theorems say: IF the host operations are these, THEN the runtime
algorithms (transcribed from `runtime/ts/runtime.ts`, cited per theorem)
equal Lean's primitives (`Nat.sub`, `Int.ediv`, `UInt64` add).

Host assumptions used (each is one clause of the ECMAScript spec for
BigInt, to be re-audited per runtime, see proposal):
  H1 `jsGt/jsSub/jsNeg`: comparison and +,- on bigints are Int's, exact,
     unbounded (arbitrary precision).
  H2 `jsTDiv/jsTMod`: BigInt `/` truncates toward zero and `%` has the
     dividend's sign -- modelled as Lean core's `Int.tdiv`/`Int.tmod`
     (which is exactly that definition in v4.36.0, Init/Data/Int/DivMod).
     Both throw on divisor 0 in JS; the runtime guards first, and the
     models below keep the guard explicit.
  H3 `jsAsUintN64`: `BigInt.asUintN(64, x)` is `x mod 2^64` in `[0,2^64)`
     for the (nonnegative, after masking inputs) values fed to it.
What the model does NOT assume: anything about `number` (doubles) --
Nat53/Int53 and Float are separate models (proposal §Stage 3).
-/

import Lean

namespace ModelRuntime

/-- H1+H2 for Lean `Nat` values carried as nonnegative bigints. -/
def jsNatSub (a b : Int) : Int := if a > b then a - b else 0

/-- `runtime/ts/runtime.ts:29` `natSub`, over the model.
Lean's primitive is `Nat.sub` (`nat_sub` in EvalPrim). -/
theorem jsNatSub_correct (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    jsNatSub a b = ((a.toNat - b.toNat : Nat) : Int) := by
  unfold jsNatSub
  omega

/-- H2 restricted to nonnegative operands is Nat division
(`Int.ofNat_tdiv`, core). `runtime.ts:34` `natDiv` guards `b = 0`
(JS throws; Lean's Nat div by 0 is 0, and the guard returns 0). -/
def jsNatDiv (a b : Int) : Int := if b = 0 then 0 else a.tdiv b

theorem jsNatDiv_correct (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    jsNatDiv a b = ((a.toNat / b.toNat : Nat) : Int) := by
  unfold jsNatDiv
  by_cases h : b = 0
  · simp [h]
  · rw [if_neg h, Int.ofNat_tdiv, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]

/-- `runtime.ts:45` `intDiv`, transcribed with H2 for the JS `/` and `%`:
Euclidean correction of truncating division. -/
def jsIntDiv (a b : Int) : Int :=
  if b = 0 then 0
  else
    let q := a.tdiv b
    if 0 ≤ a.tmod b then q
    else if 0 < b then q - 1
    else q + 1

/--jsIntDiv` equals Lean's `Int.ediv` -- the `int_div` primitive.
Proof: core's `Int.ediv_eq_tdiv` states the correction in closed form
(`a / b = a.tdiv b - if 0 ≤ a ∨ b ∣ a then 0 else sign b`); the runtime's
branch condition `0 ≤ a.tmod b` is the same proposition
(`Int.tmod_nonneg`, `Int.tmod_eq_zero_of_dvd`, `Int.sign_tmod`), and
`sign b` is `1`/`-1` by the branch on `b > 0`. -/
theorem jsIntDiv_correct (a b : Int) : jsIntDiv a b = a / b := by
  by_cases hb : b = 0
  · simp [jsIntDiv, hb]
  · -- the correction term in Int.ediv_eq_tdiv is 0 iff the JS branch takes none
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
    show jsIntDiv a b = a / b
    unfold jsIntDiv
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

/-- `runtime.ts:53` `intMod`: Euclidean modulo from truncating remainder.
Core: `Int.emod_eq_tmod` gives the closed form
(`a % b = a.tmod b + ↑(if 0 ≤ a ∨ b ∣ a then 0 else b.natAbs)`). -/
def jsIntMod (a b : Int) : Int :=
  if b = 0 then a
  else
    let r := a.tmod b
    if 0 ≤ r then r
    else if 0 < b then r + b
    else r - b

theorem jsIntMod_correct (a b : Int) : jsIntMod a b = a % b := by
  by_cases hb : b = 0
  · simp [jsIntMod, hb]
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
    unfold jsIntMod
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

/-- `BigInt.asUintN(64, _)` model (H3) and `uint64_add` as the TS backend
prints it (`Leanto/Backend/TS.lean:618`: `BigInt.asUintN(64, a + b)`). -/
def jsAsUintN64 (x : Nat) : Nat := x % 2 ^ 64

def jsU64Add (a b : Nat) : Nat := jsAsUintN64 (a + b)

theorem jsU64Add_correct (a b : UInt64) :
    jsU64Add a.toNat b.toNat = (a + b).toNat := by
  simp [jsU64Add, jsAsUintN64, UInt64.toNat_add, Nat.add_mod]

end ModelRuntime
