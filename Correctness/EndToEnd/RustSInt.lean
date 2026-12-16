import Correctness.EndToEnd.RustUInt

/-!
# Fixed-width signed primitives for the Rust links (IR-side facts and the host's operators)

What the IR evaluator's `sint<N>_<op>` computes (in Lean's `IntN`, through `sops`) on operands in
range, for the widths it evaluates (8, 16, 32, 64), against what the generated Rust's `iN`
operators compute (`Leanto/Backend/Rust.lean`, `sintPrim`): `wrapping_add`, `wrapping_sub`,
`wrapping_mul`, `wrapping_neg`, `checked_div(..).unwrap_or(..)`, `checked_rem(..).unwrap_or(..)`,
`==`, `<`, `<=` and `as iN`. Part of Correctness/EndToEnd/RustPrims.lean's table.
-/

namespace Correctness.EndToEnd.SInt

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.EndToEnd.UInt

variable {w t : Nat}

/-- A value of `iN`: in the two's-complement range. -/
def RsRng (w : Nat) (a : Int) : Prop := -2 ^ (w - 1) ≤ a ∧ a < 2 ^ (w - 1)

-- model: `wrapping_add`, `wrapping_sub`, `wrapping_mul`, `wrapping_neg` on `iN` (core::num,
-- "wrapping (modular)"): the exact result modulo `2^N`, read as a signed `N`-bit number, which is
-- `Int.bmod` by `2^N`; `x as iN` between signed widths (the Reference, "Numeric cast": sign
-- extends or truncates) is the same residue.
def hostWrapS (w : Nat) (x : Int) : Int := x.bmod (2 ^ w)

-- model: `iN::checked_div` and `checked_rem` (core::num): `None` for a zero divisor and for the
-- overflowing `MIN / -1`, else the truncated quotient or remainder (`Int.tdiv`, `Int.tmod`).
def hostCheckedDiv (w : Nat) (a b : Int) : Option Int :=
  if b = 0 ∨ (a = -2 ^ (w - 1) ∧ b = -1) then none else some (a.tdiv b)
def hostCheckedRem (w : Nat) (a b : Int) : Option Int :=
  if b = 0 ∨ (a = -2 ^ (w - 1) ∧ b = -1) then none else some (a.tmod b)

-- the generated expressions `a.checked_div(b).unwrap_or(if b == 0 { 0 } else { MIN })` and
-- `a.checked_rem(b).unwrap_or(if b == 0 { a } else { 0 })` (Leanto/Backend/Rust.lean, `sintPrim`):
-- Lean's by-zero results (0 and the dividend), `MIN / -1 = MIN` and `MIN % -1 = 0`.
def hostSDiv (w : Nat) (a b : Int) : Int :=
  (hostCheckedDiv w a b).getD (if b = 0 then 0 else -2 ^ (w - 1))
def hostSMod (w : Nat) (a b : Int) : Int :=
  (hostCheckedRem w a b).getD (if b = 0 then a else 0)

theorem rng_wOk {w : Nat} (hw : wOk w) : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := hw

theorem tdiv_rng (M : Int) {a b : Int} (ha : -M ≤ a ∧ a < M) (h0 : b ≠ 0) (h1 : b ≠ -1) :
    -M ≤ a.tdiv b ∧ a.tdiv b < M := by
  by_cases hb : b = 1
  · subst hb; simp only [Int.tdiv_one]; omega
  · have hn : 2 ≤ b.natAbs := by omega
    have hq := Int.natAbs_tdiv a b
    have hd : (a.natAbs).div b.natAbs ≤ a.natAbs / 2 := Nat.div_le_div_left hn (by decide)
    omega
theorem sops_some (hw : wOk w) : ∃ o, sops w = some o := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem sb8 {i : Int} (h : RsRng 8 i) : i.bmod Int8.size = i := by
  obtain ⟨h1, h2⟩ := h
  show i.bmod 256 = i
  rw [Int.bmod_def]; omega
theorem sb16 {i : Int} (h : RsRng 16 i) : i.bmod Int16.size = i := by
  obtain ⟨h1, h2⟩ := h
  show i.bmod 65536 = i
  rw [Int.bmod_def]; omega
theorem sb32 {i : Int} (h : RsRng 32 i) : i.bmod Int32.size = i := by
  obtain ⟨h1, h2⟩ := h
  show i.bmod 4294967296 = i
  rw [Int.bmod_def]; omega
theorem sb64 {i : Int} (h : RsRng 64 i) : i.bmod Int64.size = i := by
  obtain ⟨h1, h2⟩ := h
  show i.bmod 18446744073709551616 = i
  rw [Int.bmod_def]; omega
theorem sops_ofInt {w : Nat} (hw : wOk w) {o : SOps} (ho : sops w = some o) {a : Int} (ha : RsRng w a) : o.ofInt a = a := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl
  · obtain rfl := Option.some.inj ho
    show (Int8.ofInt a).toInt = a
    rw [Int8.toInt_ofInt, sb8 ha]
  · obtain rfl := Option.some.inj ho
    show (Int16.ofInt a).toInt = a
    rw [Int16.toInt_ofInt, sb16 ha]
  · obtain rfl := Option.some.inj ho
    show (Int32.ofInt a).toInt = a
    rw [Int32.toInt_ofInt, sb32 ha]
  · obtain rfl := Option.some.inj ho
    show (Int64.ofInt a).toInt = a
    rw [Int64.toInt_ofInt, sb64 ha]
theorem sops_ofInt_any {w : Nat} (hw : wOk w) {o : SOps} (ho : sops w = some o) (a : Int) : o.ofInt a = hostWrapS w a := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl
  · obtain rfl := Option.some.inj ho
    show (Int8.ofInt a).toInt = _
    rw [Int8.toInt_ofInt]
    rfl
  · obtain rfl := Option.some.inj ho
    show (Int16.ofInt a).toInt = _
    rw [Int16.toInt_ofInt]
    rfl
  · obtain rfl := Option.some.inj ho
    show (Int32.ofInt a).toInt = _
    rw [Int32.toInt_ofInt]
    rfl
  · obtain rfl := Option.some.inj ho
    show (Int64.ofInt a).toInt = _
    rw [Int64.toInt_ofInt]
    rfl
theorem sops_add {w : Nat} (hw : wOk w) {o : SOps} (ho : sops w = some o) {a b : Int} (ha : RsRng w a) (hb : RsRng w b) :
    o.add a b = hostWrapS w (a + b) := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl
  · obtain rfl := Option.some.inj ho
    show (Int8.ofInt a + Int8.ofInt b).toInt = _
    rw [Int8.toInt_add, Int8.toInt_ofInt, Int8.toInt_ofInt, sb8 ha, sb8 hb]
    rfl
  · obtain rfl := Option.some.inj ho
    show (Int16.ofInt a + Int16.ofInt b).toInt = _
    rw [Int16.toInt_add, Int16.toInt_ofInt, Int16.toInt_ofInt, sb16 ha, sb16 hb]
    rfl
  · obtain rfl := Option.some.inj ho
    show (Int32.ofInt a + Int32.ofInt b).toInt = _
    rw [Int32.toInt_add, Int32.toInt_ofInt, Int32.toInt_ofInt, sb32 ha, sb32 hb]
    rfl
  · obtain rfl := Option.some.inj ho
    show (Int64.ofInt a + Int64.ofInt b).toInt = _
    rw [Int64.toInt_add, Int64.toInt_ofInt, Int64.toInt_ofInt, sb64 ha, sb64 hb]
    rfl
theorem sops_sub {w : Nat} (hw : wOk w) {o : SOps} (ho : sops w = some o) {a b : Int} (ha : RsRng w a) (hb : RsRng w b) :
    o.sub a b = hostWrapS w (a - b) := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl
  · obtain rfl := Option.some.inj ho
    show (Int8.ofInt a - Int8.ofInt b).toInt = _
    rw [Int8.toInt_sub, Int8.toInt_ofInt, Int8.toInt_ofInt, sb8 ha, sb8 hb]
    rfl
  · obtain rfl := Option.some.inj ho
    show (Int16.ofInt a - Int16.ofInt b).toInt = _
    rw [Int16.toInt_sub, Int16.toInt_ofInt, Int16.toInt_ofInt, sb16 ha, sb16 hb]
    rfl
  · obtain rfl := Option.some.inj ho
    show (Int32.ofInt a - Int32.ofInt b).toInt = _
    rw [Int32.toInt_sub, Int32.toInt_ofInt, Int32.toInt_ofInt, sb32 ha, sb32 hb]
    rfl
  · obtain rfl := Option.some.inj ho
    show (Int64.ofInt a - Int64.ofInt b).toInt = _
    rw [Int64.toInt_sub, Int64.toInt_ofInt, Int64.toInt_ofInt, sb64 ha, sb64 hb]
    rfl
theorem sops_mul {w : Nat} (hw : wOk w) {o : SOps} (ho : sops w = some o) {a b : Int} (ha : RsRng w a) (hb : RsRng w b) :
    o.mul a b = hostWrapS w (a * b) := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl
  · obtain rfl := Option.some.inj ho
    show (Int8.ofInt a * Int8.ofInt b).toInt = _
    rw [Int8.toInt_mul, Int8.toInt_ofInt, Int8.toInt_ofInt, sb8 ha, sb8 hb]
    rfl
  · obtain rfl := Option.some.inj ho
    show (Int16.ofInt a * Int16.ofInt b).toInt = _
    rw [Int16.toInt_mul, Int16.toInt_ofInt, Int16.toInt_ofInt, sb16 ha, sb16 hb]
    rfl
  · obtain rfl := Option.some.inj ho
    show (Int32.ofInt a * Int32.ofInt b).toInt = _
    rw [Int32.toInt_mul, Int32.toInt_ofInt, Int32.toInt_ofInt, sb32 ha, sb32 hb]
    rfl
  · obtain rfl := Option.some.inj ho
    show (Int64.ofInt a * Int64.ofInt b).toInt = _
    rw [Int64.toInt_mul, Int64.toInt_ofInt, Int64.toInt_ofInt, sb64 ha, sb64 hb]
    rfl
theorem sops_neg {w : Nat} (hw : wOk w) {o : SOps} (ho : sops w = some o) {a : Int} (ha : RsRng w a) :
    o.neg a = hostWrapS w (-a) := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl
  · obtain rfl := Option.some.inj ho
    show (-Int8.ofInt a).toInt = _
    rw [Int8.toInt_neg, Int8.toInt_ofInt, sb8 ha]
    rfl
  · obtain rfl := Option.some.inj ho
    show (-Int16.ofInt a).toInt = _
    rw [Int16.toInt_neg, Int16.toInt_ofInt, sb16 ha]
    rfl
  · obtain rfl := Option.some.inj ho
    show (-Int32.ofInt a).toInt = _
    rw [Int32.toInt_neg, Int32.toInt_ofInt, sb32 ha]
    rfl
  · obtain rfl := Option.some.inj ho
    show (-Int64.ofInt a).toInt = _
    rw [Int64.toInt_neg, Int64.toInt_ofInt, sb64 ha]
    rfl
theorem sops_div {w : Nat} (hw : wOk w) {o : SOps} (ho : sops w = some o) {a b : Int} (ha : RsRng w a) (hb : RsRng w b) :
    o.div a b = hostSDiv w a b := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl
  · obtain rfl := Option.some.inj ho
    show (Int8.ofInt a / Int8.ofInt b).toInt = _
    rw [Int8.toInt_div, Int8.toInt_ofInt, Int8.toInt_ofInt, sb8 ha, sb8 hb]
    unfold hostSDiv hostCheckedDiv
    obtain ⟨ha1, ha2⟩ := ha
    simp only [Nat.reducePow, Nat.reduceSub, Int.reducePow, Int.reduceNeg] at ha1 ha2
    by_cases h0 : b = 0
    · subst h0; simp
    · by_cases h1 : a = -2 ^ (8 - 1) ∧ b = -1
      · obtain ⟨rfl, rfl⟩ := h1
        simp only [Int.tdiv_neg, Int.tdiv_one, Int.neg_neg]
        simp
      · have h2 : ¬ (b = 0 ∨ (a = -2 ^ (8 - 1) ∧ b = -1)) := fun h => h.elim h0 h1
        rw [if_neg h2]
        simp only [Option.getD_some]
        by_cases h3 : b = -1
        · subst h3
          have h4 : a ≠ -128 := fun h => h1 ⟨by simpa using h, rfl⟩
          simp only [Int.tdiv_neg, Int.tdiv_one]
          rw [Int.bmod_def]; omega
        · have hr := tdiv_rng 128 (a := a) (b := b) ⟨by omega, by omega⟩ h0 h3
          rw [Int.bmod_def]; omega
  · obtain rfl := Option.some.inj ho
    show (Int16.ofInt a / Int16.ofInt b).toInt = _
    rw [Int16.toInt_div, Int16.toInt_ofInt, Int16.toInt_ofInt, sb16 ha, sb16 hb]
    unfold hostSDiv hostCheckedDiv
    obtain ⟨ha1, ha2⟩ := ha
    simp only [Nat.reducePow, Nat.reduceSub, Int.reducePow, Int.reduceNeg] at ha1 ha2
    by_cases h0 : b = 0
    · subst h0; simp
    · by_cases h1 : a = -2 ^ (16 - 1) ∧ b = -1
      · obtain ⟨rfl, rfl⟩ := h1
        simp only [Int.tdiv_neg, Int.tdiv_one, Int.neg_neg]
        simp
      · have h2 : ¬ (b = 0 ∨ (a = -2 ^ (16 - 1) ∧ b = -1)) := fun h => h.elim h0 h1
        rw [if_neg h2]
        simp only [Option.getD_some]
        by_cases h3 : b = -1
        · subst h3
          have h4 : a ≠ -32768 := fun h => h1 ⟨by simpa using h, rfl⟩
          simp only [Int.tdiv_neg, Int.tdiv_one]
          rw [Int.bmod_def]; omega
        · have hr := tdiv_rng 32768 (a := a) (b := b) ⟨by omega, by omega⟩ h0 h3
          rw [Int.bmod_def]; omega
  · obtain rfl := Option.some.inj ho
    show (Int32.ofInt a / Int32.ofInt b).toInt = _
    rw [Int32.toInt_div, Int32.toInt_ofInt, Int32.toInt_ofInt, sb32 ha, sb32 hb]
    unfold hostSDiv hostCheckedDiv
    obtain ⟨ha1, ha2⟩ := ha
    simp only [Nat.reducePow, Nat.reduceSub, Int.reducePow, Int.reduceNeg] at ha1 ha2
    by_cases h0 : b = 0
    · subst h0; simp
    · by_cases h1 : a = -2 ^ (32 - 1) ∧ b = -1
      · obtain ⟨rfl, rfl⟩ := h1
        simp only [Int.tdiv_neg, Int.tdiv_one, Int.neg_neg]
        simp
      · have h2 : ¬ (b = 0 ∨ (a = -2 ^ (32 - 1) ∧ b = -1)) := fun h => h.elim h0 h1
        rw [if_neg h2]
        simp only [Option.getD_some]
        by_cases h3 : b = -1
        · subst h3
          have h4 : a ≠ -2147483648 := fun h => h1 ⟨by simpa using h, rfl⟩
          simp only [Int.tdiv_neg, Int.tdiv_one]
          rw [Int.bmod_def]; omega
        · have hr := tdiv_rng 2147483648 (a := a) (b := b) ⟨by omega, by omega⟩ h0 h3
          rw [Int.bmod_def]; omega
  · obtain rfl := Option.some.inj ho
    show (Int64.ofInt a / Int64.ofInt b).toInt = _
    rw [Int64.toInt_div, Int64.toInt_ofInt, Int64.toInt_ofInt, sb64 ha, sb64 hb]
    unfold hostSDiv hostCheckedDiv
    obtain ⟨ha1, ha2⟩ := ha
    simp only [Nat.reducePow, Nat.reduceSub, Int.reducePow, Int.reduceNeg] at ha1 ha2
    by_cases h0 : b = 0
    · subst h0; simp
    · by_cases h1 : a = -2 ^ (64 - 1) ∧ b = -1
      · obtain ⟨rfl, rfl⟩ := h1
        simp only [Int.tdiv_neg, Int.tdiv_one, Int.neg_neg]
        simp
      · have h2 : ¬ (b = 0 ∨ (a = -2 ^ (64 - 1) ∧ b = -1)) := fun h => h.elim h0 h1
        rw [if_neg h2]
        simp only [Option.getD_some]
        by_cases h3 : b = -1
        · subst h3
          have h4 : a ≠ -9223372036854775808 := fun h => h1 ⟨by simpa using h, rfl⟩
          simp only [Int.tdiv_neg, Int.tdiv_one]
          rw [Int.bmod_def]; omega
        · have hr := tdiv_rng 9223372036854775808 (a := a) (b := b) ⟨by omega, by omega⟩ h0 h3
          rw [Int.bmod_def]; omega
theorem sops_mod {w : Nat} (hw : wOk w) {o : SOps} (ho : sops w = some o) {a b : Int} (ha : RsRng w a) (hb : RsRng w b) :
    o.mod a b = hostSMod w a b := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl
  · obtain rfl := Option.some.inj ho
    show (Int8.ofInt a % Int8.ofInt b).toInt = _
    rw [Int8.toInt_mod, Int8.toInt_ofInt, Int8.toInt_ofInt, sb8 ha, sb8 hb]
    unfold hostSMod hostCheckedRem
    by_cases h0 : b = 0
    · subst h0; simp
    · by_cases h1 : a = -2 ^ (8 - 1) ∧ b = -1
      · obtain ⟨rfl, rfl⟩ := h1
        simp
      · have h2 : ¬ (b = 0 ∨ (a = -2 ^ (8 - 1) ∧ b = -1)) := fun h => h.elim h0 h1
        rw [if_neg h2]
        simp
  · obtain rfl := Option.some.inj ho
    show (Int16.ofInt a % Int16.ofInt b).toInt = _
    rw [Int16.toInt_mod, Int16.toInt_ofInt, Int16.toInt_ofInt, sb16 ha, sb16 hb]
    unfold hostSMod hostCheckedRem
    by_cases h0 : b = 0
    · subst h0; simp
    · by_cases h1 : a = -2 ^ (16 - 1) ∧ b = -1
      · obtain ⟨rfl, rfl⟩ := h1
        simp
      · have h2 : ¬ (b = 0 ∨ (a = -2 ^ (16 - 1) ∧ b = -1)) := fun h => h.elim h0 h1
        rw [if_neg h2]
        simp
  · obtain rfl := Option.some.inj ho
    show (Int32.ofInt a % Int32.ofInt b).toInt = _
    rw [Int32.toInt_mod, Int32.toInt_ofInt, Int32.toInt_ofInt, sb32 ha, sb32 hb]
    unfold hostSMod hostCheckedRem
    by_cases h0 : b = 0
    · subst h0; simp
    · by_cases h1 : a = -2 ^ (32 - 1) ∧ b = -1
      · obtain ⟨rfl, rfl⟩ := h1
        simp
      · have h2 : ¬ (b = 0 ∨ (a = -2 ^ (32 - 1) ∧ b = -1)) := fun h => h.elim h0 h1
        rw [if_neg h2]
        simp
  · obtain rfl := Option.some.inj ho
    show (Int64.ofInt a % Int64.ofInt b).toInt = _
    rw [Int64.toInt_mod, Int64.toInt_ofInt, Int64.toInt_ofInt, sb64 ha, sb64 hb]
    unfold hostSMod hostCheckedRem
    by_cases h0 : b = 0
    · subst h0; simp
    · by_cases h1 : a = -2 ^ (64 - 1) ∧ b = -1
      · obtain ⟨rfl, rfl⟩ := h1
        simp
      · have h2 : ¬ (b = 0 ∨ (a = -2 ^ (64 - 1) ∧ b = -1)) := fun h => h.elim h0 h1
        rw [if_neg h2]
        simp
theorem sops_lt {w : Nat} (hw : wOk w) {o : SOps} (ho : sops w = some o) {a b : Int} (ha : RsRng w a) (hb : RsRng w b) :
    o.lt a b = decide (a < b) := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl
  · obtain rfl := Option.some.inj ho
    show decide (Int8.ofInt a < Int8.ofInt b) = _
    have := @Int8.lt_iff_toInt_lt (Int8.ofInt a) (Int8.ofInt b)
    rw [Int8.toInt_ofInt, Int8.toInt_ofInt, sb8 ha, sb8 hb] at this
    exact decide_eq_decide.mpr this
  · obtain rfl := Option.some.inj ho
    show decide (Int16.ofInt a < Int16.ofInt b) = _
    have := @Int16.lt_iff_toInt_lt (Int16.ofInt a) (Int16.ofInt b)
    rw [Int16.toInt_ofInt, Int16.toInt_ofInt, sb16 ha, sb16 hb] at this
    exact decide_eq_decide.mpr this
  · obtain rfl := Option.some.inj ho
    show decide (Int32.ofInt a < Int32.ofInt b) = _
    have := @Int32.lt_iff_toInt_lt (Int32.ofInt a) (Int32.ofInt b)
    rw [Int32.toInt_ofInt, Int32.toInt_ofInt, sb32 ha, sb32 hb] at this
    exact decide_eq_decide.mpr this
  · obtain rfl := Option.some.inj ho
    show decide (Int64.ofInt a < Int64.ofInt b) = _
    have := @Int64.lt_iff_toInt_lt (Int64.ofInt a) (Int64.ofInt b)
    rw [Int64.toInt_ofInt, Int64.toInt_ofInt, sb64 ha, sb64 hb] at this
    exact decide_eq_decide.mpr this
theorem sops_le {w : Nat} (hw : wOk w) {o : SOps} (ho : sops w = some o) {a b : Int} (ha : RsRng w a) (hb : RsRng w b) :
    o.le a b = decide (a ≤ b) := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl
  · obtain rfl := Option.some.inj ho
    show decide (Int8.ofInt a ≤ Int8.ofInt b) = _
    have := @Int8.le_iff_toInt_le (Int8.ofInt a) (Int8.ofInt b)
    rw [Int8.toInt_ofInt, Int8.toInt_ofInt, sb8 ha, sb8 hb] at this
    exact decide_eq_decide.mpr this
  · obtain rfl := Option.some.inj ho
    show decide (Int16.ofInt a ≤ Int16.ofInt b) = _
    have := @Int16.le_iff_toInt_le (Int16.ofInt a) (Int16.ofInt b)
    rw [Int16.toInt_ofInt, Int16.toInt_ofInt, sb16 ha, sb16 hb] at this
    exact decide_eq_decide.mpr this
  · obtain rfl := Option.some.inj ho
    show decide (Int32.ofInt a ≤ Int32.ofInt b) = _
    have := @Int32.le_iff_toInt_le (Int32.ofInt a) (Int32.ofInt b)
    rw [Int32.toInt_ofInt, Int32.toInt_ofInt, sb32 ha, sb32 hb] at this
    exact decide_eq_decide.mpr this
  · obtain rfl := Option.some.inj ho
    show decide (Int64.ofInt a ≤ Int64.ofInt b) = _
    have := @Int64.le_iff_toInt_le (Int64.ofInt a) (Int64.ofInt b)
    rw [Int64.toInt_ofInt, Int64.toInt_ofInt, sb64 ha, sb64 hb] at this
    exact decide_eq_decide.mpr this

/-! ### What the evaluator's `sint` arms return -/

theorem sint_add_run (hw : wOk w) {o : SOps} (ho : sops w = some o) (a b : Int) (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) :
    runM (evalPrimArms ap (.sint w "add") [.sint w a, .sint w b]) p s = .ok (.sint w (o.add a b), s) := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl <;> (obtain rfl := Option.some.inj ho; rfl)

theorem sint_sub_run (hw : wOk w) {o : SOps} (ho : sops w = some o) (a b : Int) (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) :
    runM (evalPrimArms ap (.sint w "sub") [.sint w a, .sint w b]) p s = .ok (.sint w (o.sub a b), s) := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl <;> (obtain rfl := Option.some.inj ho; rfl)

theorem sint_mul_run (hw : wOk w) {o : SOps} (ho : sops w = some o) (a b : Int) (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) :
    runM (evalPrimArms ap (.sint w "mul") [.sint w a, .sint w b]) p s = .ok (.sint w (o.mul a b), s) := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl <;> (obtain rfl := Option.some.inj ho; rfl)

theorem sint_div_run (hw : wOk w) {o : SOps} (ho : sops w = some o) (a b : Int) (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) :
    runM (evalPrimArms ap (.sint w "div") [.sint w a, .sint w b]) p s = .ok (.sint w (o.div a b), s) := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl <;> (obtain rfl := Option.some.inj ho; rfl)

theorem sint_mod_run (hw : wOk w) {o : SOps} (ho : sops w = some o) (a b : Int) (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) :
    runM (evalPrimArms ap (.sint w "mod") [.sint w a, .sint w b]) p s = .ok (.sint w (o.mod a b), s) := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl <;> (obtain rfl := Option.some.inj ho; rfl)

theorem sint_eq_run (hw : wOk w) {o : SOps} (ho : sops w = some o) (a b : Int) (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) :
    runM (evalPrimArms ap (.sint w "eq") [.sint w a, .sint w b]) p s = .ok (.bool (decide (a = b)), s) := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl <;> (obtain rfl := Option.some.inj ho; rfl)

theorem sint_lt_run (hw : wOk w) {o : SOps} (ho : sops w = some o) (a b : Int) (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) :
    runM (evalPrimArms ap (.sint w "lt") [.sint w a, .sint w b]) p s = .ok (.bool (o.lt a b), s) := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl <;> (obtain rfl := Option.some.inj ho; rfl)

theorem sint_le_run (hw : wOk w) {o : SOps} (ho : sops w = some o) (a b : Int) (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) :
    runM (evalPrimArms ap (.sint w "le") [.sint w a, .sint w b]) p s = .ok (.bool (o.le a b), s) := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl <;> (obtain rfl := Option.some.inj ho; rfl)

theorem sint_neg_run (hw : wOk w) {o : SOps} (ho : sops w = some o) (a : Int) (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) :
    runM (evalPrimArms ap (.sint w "neg") [.sint w a]) p s = .ok (.sint w (o.neg a), s) := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl <;> (obtain rfl := Option.some.inj ho; rfl)

theorem sint_of_nat_run (hw : wOk w) {o : SOps} (ho : sops w = some o) (n : Nat) (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) :
    runM (evalPrimArms ap (.sint w "of_nat") [.nat n]) p s = .ok (.sint w (o.ofInt (Int.ofNat n)), s) := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl <;> (obtain rfl := Option.some.inj ho; rfl)

theorem sint_to_sint_run (hw : wOk w) (ht : wOk t) {o : SOps} (ho : sops t = some o) (a : Int)
    (ap : Val → List Val → EvalM Val) (p : Program) (s : EvalState) :
    runM (evalPrimArms ap (.sint w s!"to_sint{t}") [.sint w a]) p s = .ok (.sint t (o.ofInt a), s) := by
  rcases rng_wOk hw with rfl | rfl | rfl | rfl <;> rcases rng_wOk ht with rfl | rfl | rfl | rfl <;>
    (obtain rfl := Option.some.inj ho; rfl)

end Correctness.EndToEnd.SInt
