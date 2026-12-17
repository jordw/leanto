import Leanto.Runtime.HostTS
import Leanto.Bounded
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `runtime/ts/runtime.ts`: the arithmetic cores equal Lean's primitives (M4)

Each runtime function is transcribed line by line (its source quoted verbatim
above its definition, checked by `tests/correctness/run.sh`) over the host model
in `Leanto/Runtime/HostTS.lean`, whose H-clauses are the trusted part:

* H1 bigint `+ - *` exact; H2 bigint `/` truncates toward zero, `%` takes the
  dividend's sign, zero guarded by the runtime; H3 `BigInt.asUintN`/`asIntN`;
  H4 number = IEEE binary64 round-to-nearest (`Binary64`: `exact`, `up`, `down`);
  H5 number `%` is exact; H6 `Number(bigint)` rounds as H4.

Lean's primitives (Leanto/IR/EvalPrim.lean):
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

/- source: runtime/ts/runtime.ts
export function natSub(a: bigint, b: bigint): bigint {
  return a > b ? a - b : 0n;
}
-/
/-- `natSub`: `Nat` subtraction truncates at zero. -/
def natSub (a b : Int) : Int := if a > b then a - b else 0

theorem natSub_correct (a b : Nat) : natSub a b = ((a - b : Nat) : Int) := by
  unfold natSub
  split <;> omega

/- source: runtime/ts/runtime.ts
export function natDiv(a: bigint, b: bigint): bigint {
  return b === 0n ? 0n : a / b;
}
-/
/-- `natDiv`: division by zero is zero. -/
def natDiv (a b : Int) : Int := if b = 0 then 0 else a.tdiv b

theorem natDiv_correct (a b : Nat) : natDiv a b = ((a / b : Nat) : Int) := by
  unfold natDiv
  by_cases hb : b = 0
  · subst hb; simp
  · rw [if_neg (by omega), Int.ofNat_tdiv]

/- source: runtime/ts/runtime.ts
export function natMod(a: bigint, b: bigint): bigint {
  return b === 0n ? a : a % b;
}
-/
/-- `natMod`: modulo zero is the dividend. -/
def natMod (a b : Int) : Int := if b = 0 then a else a.tmod b

theorem natMod_correct (a b : Nat) : natMod a b = ((a % b : Nat) : Int) := by
  unfold natMod
  by_cases hb : b = 0
  · subst hb; simp
  · rw [if_neg (by omega), ← Int.ofNat_tmod]

/- source: runtime/ts/runtime.ts
export function intDiv(a: bigint, b: bigint): bigint {
  if (b === 0n) return 0n;
  const q = a / b; // truncates toward zero
  if (a % b >= 0n) return q;
  return b > 0n ? q - 1n : q + 1n;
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

/-- `intDiv` equals Lean's `Int.ediv`, the `int_div` primitive. Proof from
`docs/spikes/proofs-0.8/ModelRuntime.lean`: core's `Int.ediv_eq_tdiv` gives the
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

/- source: runtime/ts/runtime.ts
export function intMod(a: bigint, b: bigint): bigint {
  if (b === 0n) return a;
  const r = a % b; // has the sign of a
  if (r >= 0n) return r;
  return b > 0n ? r + b : r - b;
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

/- source: runtime/ts/runtime.ts
export function intToNat(a: bigint): bigint {
  return a < 0n ? 0n : a;
}
-/
/-- `intToNat`: negative values become 0. -/
def intToNat (a : Int) : Int := if a < 0 then 0 else a

theorem intToNat_correct (a : Int) : intToNat a = ((a.toNat : Nat) : Int) := by
  unfold intToNat
  split <;> omega

/- source: runtime/ts/runtime.ts
export function intNatAbs(a: bigint): bigint {
  return a < 0n ? -a : a;
}
-/
/-- `intNatAbs`: `Int.natAbs`. -/
def intNatAbs (a : Int) : Int := if a < 0 then -a else a

theorem intNatAbs_correct (a : Int) : intNatAbs a = ((a.natAbs : Nat) : Int) := by
  unfold intNatAbs
  split <;> omega

/-! ## `Nat53` and `Int53` (H4, H6): `number` values of magnitude at most `2^53 - 1`

The runtime's `sat53` clamps a `number` to the bound. `sat53_rnd` is the whole
saturation argument: rounding leaves a value within `2^53` alone (`Binary64.exact`)
and keeps one beyond it beyond the bound (`Binary64.up`/`down`), so clamping
after rounding equals clamping. `clamp_eq_sat` says Lean's `Int53.clamp` is `sat53`. -/

/- source: runtime/ts/runtime.ts
function sat53(x: number): number { return x > MAX53 ? MAX53 : x < -MAX53 ? -MAX53 : x + 0; }
-/
/-- `sat53`, transcribed. (`x + 0` only normalises `-0`, which the model
identifies with `0`.) -/
def sat53 (x : Int) : Int := if x > max53 then max53 else if x < -max53 then -max53 else x

theorem clamp_eq_sat (x : Int) : Leanto.Int53.clamp x = sat53 x := by
  unfold Leanto.Int53.clamp sat53 max53 Leanto.max53
  simp only [Int.min_def, Int.max_def]
  repeat' split
  all_goals omega

theorem sat53_rnd (f : Binary64) (y : Int) : sat53 (f.rnd y) = sat53 y := by
  by_cases h1 : -9007199254740992 ≤ y ∧ y ≤ 9007199254740992
  · rw [f.exact y h1.1 h1.2]
  · have hy : 9007199254740992 < y ∨ y < -9007199254740992 := by omega
    rcases hy with hy | hy
    · have hr := f.up y hy
      unfold sat53 max53
      repeat' split
      all_goals omega
    · have hr := f.down y hy
      unfold sat53 max53
      repeat' split
      all_goals omega

/- source: runtime/ts/runtime.ts
export function n53(n: bigint): number { return n > 9007199254740991n ? MAX53 : Number(n); }
-/
/-- `n53`: `Nat53.ofNat`, with `Number(n)` as `f.rnd n` (H6). -/
def n53 (f : Binary64) (n : Int) : Int := if n > max53 then max53 else f.rnd n

theorem n53_correct (f : Binary64) (n : Nat) :
    n53 f n = ((Leanto.Nat53.ofNat n).val : Int) := by
  rw [Leanto.Nat53.val_ofNat]
  unfold n53
  by_cases h : n ≤ Leanto.max53
  · have hm : ¬ ((n : Int) > max53) := by unfold max53; unfold Leanto.max53 at h; omega
    have hr := f.exact (n : Int) (by omega) (by unfold Leanto.max53 at h; omega)
    rw [if_neg hm, hr]
    simp [Nat.min_def, h]
  · have hm : (n : Int) > max53 := by unfold max53; unfold Leanto.max53 at h; omega
    have hmin : Nat.min n Leanto.max53 = Leanto.max53 := Nat.min_eq_right (Nat.le_of_not_le h)
    rw [if_pos hm, hmin]
    simp [max53, Leanto.max53]

/- source: runtime/ts/runtime.ts
export function i53(n: bigint): number { return n > 9007199254740991n ? MAX53 : n < -9007199254740991n ? -MAX53 : Number(n); }
-/
/-- `i53`: `Int53.ofInt`, `Number(n)` as `f.rnd n`. -/
def i53 (f : Binary64) (n : Int) : Int :=
  if n > max53 then max53 else if n < -max53 then -max53 else f.rnd n

theorem i53_eq_sat (f : Binary64) (n : Int) : i53 f n = sat53 n := by
  unfold i53 sat53 max53
  by_cases h1 : -9007199254740992 ≤ n ∧ n ≤ 9007199254740992
  · rw [f.exact n h1.1 h1.2]
  · have hn : n < -9007199254740992 ∨ 9007199254740992 < n := by omega
    rcases hn with hn | hn
    · repeat' split
      all_goals omega
    · repeat' split
      all_goals omega

theorem i53_correct (f : Binary64) (n : Int) :
    i53 f n = (Leanto.Int53.ofInt n).val := by
  rw [Leanto.Int53.val_ofInt, clamp_eq_sat, i53_eq_sat]

/- source: runtime/ts/runtime.ts
export function addN53(a: number, b: number): number { return sat53(a + b); }
-/
/-- `addN53`: `sat53(a + b)`, with `a + b` rounded (H4). -/
def addN53 (f : Binary64) (a b : Int) : Int := sat53 (f.rnd (a + b))

theorem addN53_correct (f : Binary64) (a b : Leanto.Nat53) :
    addN53 f (a.val : Int) (b.val : Int) = ((a + b).val : Int) := by
  unfold addN53
  rw [sat53_rnd, Leanto.Nat53.val_add, ← clamp_eq_sat]
  unfold Leanto.Int53.clamp Leanto.max53
  have ha := a.le
  have hb := b.le
  unfold Leanto.max53 at ha hb
  simp only [Int.min_def, Int.max_def, Nat.min_def]
  repeat' split
  all_goals omega

/- source: runtime/ts/runtime.ts
export function subN53(a: number, b: number): number { return a > b ? a - b : 0; }
-/
/-- `subN53`: truncated at zero, as `Nat`. -/
def subN53 (f : Binary64) (a b : Int) : Int := if a > b then f.rnd (a - b) else 0

theorem subN53_correct (f : Binary64) (a b : Leanto.Nat53) :
    subN53 f (a.val : Int) (b.val : Int) = ((a - b).val : Int) := by
  unfold subN53
  rw [Leanto.Nat53.val_sub]
  have ha := a.le
  have hb := b.le
  unfold Leanto.max53 at ha hb
  by_cases h : (a.val : Int) > b.val
  · rw [if_pos h, f.exact ((a.val : Int) - b.val) (by omega) (by omega)]
    omega
  · rw [if_neg h]
    omega

/- source: runtime/ts/runtime.ts
export function mulN53(a: number, b: number): number { return sat53(a * b); }
-/
/-- `mulN53`: `sat53(a * b)`. -/
def mulN53 (f : Binary64) (a b : Int) : Int := sat53 (f.rnd (a * b))

theorem mulN53_correct (f : Binary64) (a b : Leanto.Nat53) :
    mulN53 f (a.val : Int) (b.val : Int) = ((a * b).val : Int) := by
  unfold mulN53
  rw [sat53_rnd, Leanto.Nat53.val_mul, ← clamp_eq_sat]
  unfold Leanto.Int53.clamp Leanto.max53
  have hab : ((a.val * b.val : Nat) : Int) = (a.val : Int) * (b.val : Int) := by push_cast; rfl
  rw [← hab]
  generalize a.val * b.val = p
  simp only [Int.min_def, Int.max_def, Nat.min_def]
  repeat' split
  all_goals omega

/- source: runtime/ts/runtime.ts
export function divN53(a: number, b: number): number { return b === 0 ? 0 : Number(BigInt(a) / BigInt(b)); }
-/
/-- `divN53`: `Nat` division, zero for a zero divisor. -/
def divN53 (f : Binary64) (a b : Int) : Int := if b = 0 then 0 else f.rnd (a.tdiv b)

theorem divN53_correct (f : Binary64) (a b : Leanto.Nat53) :
    divN53 f (a.val : Int) (b.val : Int) = ((a / b).val : Int) := by
  unfold divN53
  rw [Leanto.Nat53.val_div]
  have ha := a.le
  unfold Leanto.max53 at ha
  by_cases hb : b.val = 0
  · rw [if_pos (by omega), hb]
    simp
  · rw [if_neg (by omega), ← Int.ofNat_tdiv]
    have hle : a.val / b.val ≤ a.val := Nat.div_le_self _ _
    generalize a.val / b.val = q at hle ⊢
    rw [f.exact (q : Int) (by omega) (by omega)]

/- source: runtime/ts/runtime.ts
export function modN53(a: number, b: number): number { return b === 0 ? a : a % b; }
-/
/-- `modN53`: modulo zero is the dividend; `%` on numbers is exact (H5). -/
def modN53 (a b : Int) : Int := if b = 0 then a else a.tmod b

theorem modN53_correct (a b : Leanto.Nat53) :
    modN53 (a.val : Int) (b.val : Int) = ((a % b).val : Int) := by
  unfold modN53
  rw [Leanto.Nat53.val_mod]
  by_cases hb : b.val = 0
  · rw [if_pos (by omega), hb]
    simp
  · rw [if_neg (by omega), ← Int.ofNat_tmod]

/- source: runtime/ts/runtime.ts
export function negI53(a: number): number { return 0 - a; }
-/
/-- `negI53`: `0 - a`, exact for `|a| ≤ max53`. -/
def negI53 (f : Binary64) (a : Int) : Int := f.rnd (0 - a)

theorem negI53_correct (f : Binary64) (a : Leanto.Int53) :
    negI53 f a.val = (-a).val := by
  unfold negI53
  rw [Leanto.Int53.val_neg]
  have hle := a.le
  unfold Leanto.max53 at hle
  rw [f.exact (0 - a.val) (by omega) (by omega)]
  omega

/- source: runtime/ts/runtime.ts
export function addI53(a: number, b: number): number { return sat53(a + b); }
-/
/-- `addI53`: `sat53(a + b)`. -/
def addI53 (f : Binary64) (a b : Int) : Int := sat53 (f.rnd (a + b))

theorem addI53_correct (f : Binary64) (a b : Leanto.Int53) :
    addI53 f a.val b.val = (a + b).val := by
  unfold addI53
  rw [sat53_rnd, Leanto.Int53.val_add, clamp_eq_sat]

/- source: runtime/ts/runtime.ts
export function subI53(a: number, b: number): number { return sat53(a - b); }
-/
/-- `subI53`: `sat53(a - b)`. -/
def subI53 (f : Binary64) (a b : Int) : Int := sat53 (f.rnd (a - b))

theorem subI53_correct (f : Binary64) (a b : Leanto.Int53) :
    subI53 f a.val b.val = (a - b).val := by
  unfold subI53
  rw [sat53_rnd, Leanto.Int53.val_sub, clamp_eq_sat]

/- source: runtime/ts/runtime.ts
export function mulI53(a: number, b: number): number { return sat53(a * b); }
-/
/-- `mulI53`: `sat53(a * b)`. -/
def mulI53 (f : Binary64) (a b : Int) : Int := sat53 (f.rnd (a * b))

theorem mulI53_correct (f : Binary64) (a b : Leanto.Int53) :
    mulI53 f a.val b.val = (a * b).val := by
  unfold mulI53
  rw [sat53_rnd, Leanto.Int53.val_mul, clamp_eq_sat]

/- source: runtime/ts/runtime.ts
export function divI53(a: number, b: number): number { return sat53(Number(intDiv(BigInt(a), BigInt(b)))); }
-/
/-- `divI53`: `Int` division (Euclidean), saturated. -/
def divI53 (f : Binary64) (a b : Int) : Int := sat53 (f.rnd (intDiv a b))

theorem divI53_correct (f : Binary64) (a b : Leanto.Int53) :
    divI53 f a.val b.val = (a / b).val := by
  unfold divI53
  rw [intDiv_correct, sat53_rnd, Leanto.Int53.val_div, clamp_eq_sat]

/- source: runtime/ts/runtime.ts
export function modI53(a: number, b: number): number { return Number(intMod(BigInt(a), BigInt(b))); }
-/
/-- `modI53`: `Int` remainder (Euclidean, never negative); `Number(…)` is H6. -/
def modI53 (f : Binary64) (a b : Int) : Int := f.rnd (intMod a b)

theorem modI53_correct (f : Binary64) (a b : Leanto.Int53) :
    modI53 f a.val b.val = (a % b).val := by
  unfold modI53
  rw [intMod_correct, Leanto.Int53.val_mod, clamp_eq_sat]
  have ha := a.le
  have hb := b.le
  unfold Leanto.max53 at ha hb
  unfold sat53 max53
  by_cases hz : b.val = 0
  · rw [hz, Int.emod_zero, f.exact a.val (by omega) (by omega)]
    repeat' split
    all_goals omega
  · have h1 := Int.emod_lt a.val hz
    have h2 := Int.emod_nonneg a.val hz
    rw [f.exact (a.val % b.val) (by omega) (by omega)]
    repeat' split
    all_goals omega

/-! ## Shift counts (`sintShift`): the amount reduced modulo the width

The printed shift is `a << sintShift(b, bits)` (Leanto/Backend/TS.lean:648). Lean's
`Int8.shiftLeft a b` shifts by `b.toBitVec.smod 8`, whose `toInt` is the floored
remainder (`BitVec.toInt_smod`, `Int.fmod_eq_emod`). The shift amount is in `[0, bits)`,
so its `toInt` is its `toNat`, the amount Lean shifts by. -/

/- source: runtime/ts/runtime.ts
export function sintShift(a: bigint, bits: number): bigint {
  const b = BigInt(bits);
  const r = a % b;
  return (r < 0n ? r + b : r) % b;
}
-/
/-- `sintShift`: the count taken modulo `bits`, nonnegative (JS `%` truncates). -/
def sintShift (a : Int) (bits : Nat) : Int :=
  let b : Int := bits
  let r := a.tmod b
  (if r < 0 then r + b else r).tmod b

/-- `sintShift` is the Euclidean remainder `a % bits` (the `intMod` of the
spike: `intMod_correct`, for a positive width). -/
theorem sintShift_eq_emod (a : Int) (bits : Nat) (hb : 0 < bits) :
    sintShift a bits = a % bits := by
  have hI := intMod_correct a bits
  unfold intMod at hI
  have hne : (bits : Int) ≠ 0 := by omega
  rw [if_neg hne] at hI
  have hm0 := Int.emod_nonneg a hne
  have hmL := Int.emod_lt a hne
  unfold sintShift
  dsimp only at hI ⊢
  generalize a.tmod (bits : Int) = r at hI ⊢
  by_cases hr : 0 ≤ r
  · rw [if_pos hr] at hI
    have hnr : ¬ r < 0 := by omega
    rw [if_neg hnr, ← hI, Int.tmod_eq_emod_of_nonneg hr, Int.emod_eq_of_lt hr (by omega)]
  · have hpos : (0 : Int) < bits := by omega
    rw [if_neg hr, if_pos hpos] at hI
    rw [if_pos (show r < 0 by omega), ← hI, Int.tmod_eq_emod_of_nonneg (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)]

/-- The shift count as Lean reads it: `(b.toBitVec.smod width).toNat`, read through `toInt`. -/
theorem sintShift_correct (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64)
    (a : Int) (hx1 : -(2 : Int) ^ (bits - 1) ≤ a) (hx2 : a < 2 ^ (bits - 1)) :
    sintShift a bits = ((BitVec.ofInt bits a).smod (BitVec.ofNat bits bits)).toInt := by
  have hw : 1 ≤ bits := by omega
  have hw8 : (BitVec.ofNat bits bits).toInt = (bits : Int) := by
    rcases hb with rfl | rfl | rfl | rfl <;> decide
  rw [sintShift_eq_emod a bits (by omega), BitVec.toInt_smod, toInt_ofInt_range bits hw a hx1 hx2, hw8,
    Int.fmod_eq_emod, if_pos (Or.inl (by omega)), Int.add_zero]

/-! ## `IntN` (`sint<bits>`): the operations the printer wraps with `BigInt.asIntN`

The printer emits `BigInt.asIntN(bits, sintOp(a, b))` (Leanto/Backend/TS.lean:645).
The Lean primitive is `Int8.div` and its siblings, whose `toInt` is the `BitVec`
operation's (`Int8.toInt x = x.toBitVec.toInt`, Lean's `BitVec.toInt_sdiv`,
`BitVec.toInt_srem`). Operands are in the window `[-2^(w-1), 2^(w-1))` (an `IntN`
value), which `toInt_ofInt_range` reads back. Not covered: `sintShift`, `sintPow` (they
need the `BitVec` shift and power lemmas for symbolic widths); see the report. -/

/- source: runtime/ts/runtime.ts
export function sintDiv(a: bigint, b: bigint): bigint {
  return b === 0n ? 0n : a / b;
}
-/
/-- `sintDiv`: truncating; zero for a zero divisor. The overflow `min / -1` is
`max + 1` here, which `asIntN` wraps. -/
def sintDiv (a b : Int) : Int := if b = 0 then 0 else a.tdiv b

theorem sintDiv_correct (w : Nat) (hw : 1 ≤ w) (x y : Int)
    (hx1 : -(2 : Int) ^ (w - 1) ≤ x) (hx2 : x < 2 ^ (w - 1))
    (hy1 : -(2 : Int) ^ (w - 1) ≤ y) (hy2 : y < 2 ^ (w - 1)) :
    asIntN w (sintDiv x y) = ((BitVec.ofInt w x).sdiv (BitVec.ofInt w y)).toInt := by
  rw [BitVec.toInt_sdiv, toInt_ofInt_range w hw x hx1 hx2, toInt_ofInt_range w hw y hy1 hy2,
    bmod_eq_asIntN w hw]
  congr 1
  unfold sintDiv
  by_cases hy : y = 0
  · rw [if_pos hy, hy, Int.tdiv_zero]
  · rw [if_neg hy]

/- source: runtime/ts/runtime.ts
export function sintMod(a: bigint, b: bigint): bigint {
  return b === 0n ? a : a % b;
}
-/
/-- `sintMod`: `BitVec.srem`'s sign of the dividend; the dividend for a zero divisor. -/
def sintMod (a b : Int) : Int := if b = 0 then a else a.tmod b

/-- `sintMod` stays in the window (its sign is the dividend's). -/
theorem sintMod_mem (w : Nat) (hw : 1 ≤ w) (x y : Int)
    (hx1 : -(2 : Int) ^ (w - 1) ≤ x) (hx2 : x < 2 ^ (w - 1))
    (hy1 : -(2 : Int) ^ (w - 1) ≤ y) (hy2 : y < 2 ^ (w - 1)) :
    -(2 : Int) ^ (w - 1) ≤ sintMod x y ∧ sintMod x y < 2 ^ (w - 1) := by
  have h1 := BitVec.le_toInt ((BitVec.ofInt w x).srem (BitVec.ofInt w y))
  have h2 := BitVec.toInt_lt (x := (BitVec.ofInt w x).srem (BitVec.ofInt w y))
  rw [BitVec.toInt_srem, toInt_ofInt_range w hw x hx1 hx2, toInt_ofInt_range w hw y hy1 hy2] at h1 h2
  have hm : sintMod x y = x.tmod y := by
    unfold sintMod
    by_cases hy : y = 0
    · rw [if_pos hy, hy, Int.tmod_zero]
    · rw [if_neg hy]
  rw [hm]
  exact ⟨h1, h2⟩

theorem sintMod_correct (w : Nat) (hw : 1 ≤ w) (x y : Int)
    (hx1 : -(2 : Int) ^ (w - 1) ≤ x) (hx2 : x < 2 ^ (w - 1))
    (hy1 : -(2 : Int) ^ (w - 1) ≤ y) (hy2 : y < 2 ^ (w - 1)) :
    asIntN w (sintMod x y) = ((BitVec.ofInt w x).srem (BitVec.ofInt w y)).toInt := by
  have h1 := BitVec.le_toInt ((BitVec.ofInt w x).srem (BitVec.ofInt w y))
  have h2 := BitVec.toInt_lt (x := (BitVec.ofInt w x).srem (BitVec.ofInt w y))
  rw [BitVec.toInt_srem, toInt_ofInt_range w hw x hx1 hx2, toInt_ofInt_range w hw y hy1 hy2] at h1 h2 ⊢
  have hm : sintMod x y = x.tmod y := by
    unfold sintMod
    by_cases hy : y = 0
    · rw [if_pos hy, hy, Int.tmod_zero]
    · rw [if_neg hy]
  rw [hm, asIntN_of_range w hw _ h1 h2]

/- source: runtime/ts/runtime.ts
export function sintAbs(a: bigint): bigint {
  return a < 0n ? -a : a;
}
-/
/-- `sintAbs`: the magnitude; `-min` overflows to `min`, which `asIntN` wraps. -/
def sintAbs (a : Int) : Int := if a < 0 then -a else a

theorem sintAbs_correct (w : Nat) (hw : 1 ≤ w) (x : Int)
    (hx1 : -(2 : Int) ^ (w - 1) ≤ x) (hx2 : x < 2 ^ (w - 1)) :
    asIntN w (sintAbs x) = (BitVec.abs (BitVec.ofInt w x)).toInt := by
  have hx := toInt_ofInt_range w hw x hx1 hx2
  have hc := BitVec.toInt_eq_msb_cond (BitVec.ofInt w x)
  rw [hx] at hc
  have hl := (BitVec.ofInt w x).isLt
  have hl' : ((BitVec.ofInt w x).toNat : Int) < 2 ^ w := by exact_mod_cast hl
  unfold BitVec.abs sintAbs
  by_cases hm : (BitVec.ofInt w x).msb = true
  · rw [if_pos hm] at hc
    rw [if_pos hm]
    have hneg : x < 0 := by omega
    rw [if_pos hneg, ← bmod_eq_asIntN w hw, show (BitVec.ofInt w x).neg = -(BitVec.ofInt w x) from rfl,
      BitVec.toInt_neg, hx]
  · rw [if_neg hm] at hc
    rw [if_neg hm]
    have hnn : ¬ x < 0 := by omega
    rw [if_neg hnn, asIntN_of_range w hw x hx1 hx2, hx]

/- source: runtime/ts/runtime.ts
export function sintToNat(a: bigint): bigint {
  return a < 0n ? 0n : a;
}
-/
/-- `sintToNat`: negatives become 0. -/
def sintToNat (a : Int) : Int := if a < 0 then 0 else a

theorem sintToNat_correct (w : Nat) (hw : 1 ≤ w) (x : Int)
    (hx1 : -(2 : Int) ^ (w - 1) ≤ x) (hx2 : x < 2 ^ (w - 1)) :
    sintToNat x = (BitVec.ofInt w x).toInt.toNat := by
  rw [toInt_ofInt_range w hw x hx1 hx2]
  unfold sintToNat
  split <;> omega

/-! ## `sintPow`: square-and-multiply, every product wrapped

`sintPowLoop` transcribes the `while` loop of `sintPow` (runtime/ts/runtime.ts):
`n & 1n` is `n % 2`, `n >>= 1n` is `n / 2`, and both products are wrapped.
The BitVec image of the loop is `acc * base ^ n`; `BitVec.pow` is the wrapping
power that Lean's `IntN.pow` (`x ^ (n+1) = x ^ n * x`) reduces to. -/

/-- One loop state per call: `acc`, `base`, and the remaining exponent `n`. -/
def sintPowLoop (bits : Nat) (acc base : Int) (n : Nat) : Int :=
  if h : n = 0 then acc
  else
    sintPowLoop bits (if n % 2 = 1 then asIntN bits (acc * base) else acc)
      (asIntN bits (base * base)) (n / 2)
termination_by n
decreasing_by omega

theorem sintPowLoop_zero (bits : Nat) (acc base : Int) : sintPowLoop bits acc base 0 = acc := by
  rw [sintPowLoop, dif_pos rfl]

theorem sintPowLoop_ne (bits : Nat) (acc base : Int) (n : Nat) (h : n ≠ 0) :
    sintPowLoop bits acc base n =
      sintPowLoop bits (if n % 2 = 1 then asIntN bits (acc * base) else acc)
        (asIntN bits (base * base)) (n / 2) := by
  rw [sintPowLoop, dif_neg h]

theorem asIntN_range (w : Nat) (hw : 1 ≤ w) (x : Int) :
    -(2:Int) ^ (w - 1) ≤ asIntN w x ∧ asIntN w x < 2 ^ (w - 1) := by
  have h := bmod_eq_asIntN w hw x
  have h1 := BitVec.le_toInt (BitVec.ofInt w x)
  have h2 := BitVec.toInt_lt (x := BitVec.ofInt w x)
  rw [BitVec.toInt_ofInt, h] at h1 h2
  exact ⟨h1, h2⟩

theorem asIntN_idem (w : Nat) (hw : 1 ≤ w) (x : Int) : asIntN w (asIntN w x) = asIntN w x :=
  asIntN_of_range w hw _ (asIntN_range w hw x).1 (asIntN_range w hw x).2

theorem ofInt_asIntN (w : Nat) (hw : 1 ≤ w) (x : Int) :
    BitVec.ofInt w (asIntN w x) = BitVec.ofInt w x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt, bmod_eq_asIntN w hw (asIntN w x),
    bmod_eq_asIntN w hw x, asIntN_idem w hw]

/-- The loop's window: an in-window `acc` stays in the window, and so does the result. -/
theorem sintPowLoop_window (w : Nat) (hw : 1 ≤ w) (n : Nat) :
    ∀ acc base : Int, asIntN w acc = acc →
      asIntN w (sintPowLoop w acc base n) = sintPowLoop w acc base n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc base hacc
    by_cases h0 : n = 0
    · subst h0
      rw [sintPowLoop_zero]
      exact hacc
    · rw [sintPowLoop_ne w acc base n h0]
      apply ih (n / 2) (by omega)
      split
      · exact asIntN_idem w hw _
      · exact hacc

theorem bv_pow_double {w : Nat} (B : BitVec w) (k : Nat) : (B * B) ^ k = B ^ (2 * k) := by
  induction k with
  | zero => rw [Nat.mul_zero, BitVec.pow_zero, BitVec.pow_zero]
  | succ k ih =>
    rw [BitVec.pow_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, BitVec.pow_succ,
      BitVec.pow_succ, BitVec.mul_assoc]

/-- The loop's BitVec image: `acc * base ^ n`. -/
theorem sintPowLoop_bv (w : Nat) (hw : 1 ≤ w) (n : Nat) :
    ∀ acc base : Int, BitVec.ofInt w (sintPowLoop w acc base n) =
      BitVec.ofInt w acc * (BitVec.ofInt w base) ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc base
    by_cases h0 : n = 0
    · subst h0
      rw [sintPowLoop_zero, BitVec.pow_zero, BitVec.mul_one]
    · rw [sintPowLoop_ne w acc base n h0, ih (n / 2) (by omega)]
      have hA : BitVec.ofInt w (if n % 2 = 1 then asIntN w (acc * base) else acc) =
          if n % 2 = 1 then BitVec.ofInt w acc * BitVec.ofInt w base else BitVec.ofInt w acc := by
        split
        · rw [ofInt_asIntN w hw, BitVec.ofInt_mul]
        · rfl
      have hB : BitVec.ofInt w (asIntN w (base * base)) = BitVec.ofInt w base * BitVec.ofInt w base := by
        rw [ofInt_asIntN w hw, BitVec.ofInt_mul]
      rw [hA, hB, bv_pow_double]
      by_cases hodd : n % 2 = 1
      · rw [if_pos hodd]
        have hn : n = 2 * (n / 2) + 1 := by omega
        have key : BitVec.ofInt w base ^ n =
            BitVec.ofInt w base * BitVec.ofInt w base ^ (2 * (n / 2)) := by
          calc BitVec.ofInt w base ^ n
              = BitVec.ofInt w base ^ (2 * (n / 2) + 1) := by rw [← hn]
            _ = BitVec.ofInt w base ^ (2 * (n / 2)) * BitVec.ofInt w base := BitVec.pow_succ
            _ = BitVec.ofInt w base * BitVec.ofInt w base ^ (2 * (n / 2)) := BitVec.mul_comm _ _
        rw [key, BitVec.mul_assoc]
      · rw [if_neg hodd]
        have he : 2 * (n / 2) = n := by omega
        rw [he]

theorem sintPow_correct (bits : Nat) (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64)
    (a : Int) (n : Nat) :
    sintPowLoop bits 1 a n = (BitVec.ofInt bits a ^ n).toInt := by
  have hw : 1 ≤ bits := by omega
  have hone : asIntN bits 1 = 1 :=
    asIntN_of_range bits hw 1 (by rcases hb with rfl | rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl | rfl <;> decide)
  have hwin := sintPowLoop_window bits hw n 1 a hone
  have hbv := sintPowLoop_bv bits hw n 1 a
  have h1 : BitVec.ofInt bits (1 : Int) = 1#bits := by
    rcases hb with rfl | rfl | rfl | rfl <;> rfl
  rw [h1, BitVec.one_mul] at hbv
  calc sintPowLoop bits 1 a n
      = (BitVec.ofInt bits (sintPowLoop bits 1 a n)).toInt := by
        rw [BitVec.toInt_ofInt, bmod_eq_asIntN bits hw, hwin]
    _ = (BitVec.ofInt bits a ^ n).toInt := by rw [hbv]

/-- `IntN.pow` as the runtime computes it: the loop from `acc = 1`. -/
/- source: runtime/ts/runtime.ts
export function sintPow(bits: number, a: bigint, n: bigint): bigint {
  let acc = 1n;
  let base = a;
  while (n > 0n) {
    if (n & 1n) acc = BigInt.asIntN(bits, acc * base);
    base = BigInt.asIntN(bits, base * base);
    n >>= 1n;
  }
  return acc;
}
-/
def sintPow (bits : Nat) (a : Int) (n : Nat) : Int := sintPowLoop bits 1 a n

end Correctness.Runtime.TS
