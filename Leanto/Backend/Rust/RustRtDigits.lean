import Leanto.Backend.Rust.RustRtInt
/-!
# What turns a number into something else, and back, from the text of num.rs
-/
namespace Leanto.Backend.Rust.Rt
open Correctness.Runtime.Rust Correctness.Runtime.RustStd Correctness.Runtime.RustNumber Leanto.Verification
set_option maxRecDepth 8000
variable {n : Nat} {al : Nat → V → Bool}

/-! ## The operators that compare -/

/-- What `o` says of an order. -/
def says (o : String) (r : Ordering) : Option V :=
  if o = "<" then .some (.b (r == .lt)) else if o = "<=" then .some (.b (r != .gt)) else if o = ">" then .some (.b (r == .gt)) else if o = ">=" then .some (.b (r != .lt)) else Option.none
theorem told_is {o r} (h : o ≠ "==" ∧ o ≠ "!=") : told o (.some (ordV r)) = says o r := by
  unfold told; simp only [h.1, h.2, ite_false]; unfold ordered says; cases r <;> simp only [ordV, compare] <;> rfl
theorem compare_nat (a b : N) {o} (h : o ≠ "==" ∧ o ≠ "!=") : op (n + 52) (rtMod al) o (natV a) (natV b) = says o (natCmp a b) := by
  rw [op_call (comparing_nat a b h), partial_is]; exact told_is h
theorem comparing_int (a b : Z) {o} (h : o ≠ "==" ∧ o ≠ "!=") : comparing o (intV a) (intV b) = .some "PartialOrd for Int::partial_cmp" := by
  unfold comparing; simp only [typeOf_int, h.1, h.2, or_self, ite_false, or_true, ite_true]; rfl
theorem compare_int (a b : Z) {o} (h : o ≠ "==" ∧ o ≠ "!=") : op (n + 82) (rtMod al) o (intV a) (intV b) = says o (intCmp a b) := by
  rw [op_call (comparing_int a b h), ipartial_is]; exact told_is h
/-! `==` and `!=` of two are derived. -/
theorem same_nat (a b : N) : same (natV a) (natV b) = .some (decide (a = b)) := by cases a <;> cases b <;> simp [natV, same, Int.natCast_inj]
theorem same_int (a b : Z) : same (intV a) (intV b) = .some (decide (a = b)) := by cases a <;> cases b <;> simp [intV, same]
theorem eq_nat (a b : N) : op (n + 1) (rtMod al) "==" (natV a) (natV b) = .some (.b (decide (a = b))) := by
  rw [op_own (by unfold comparing; simp [typeOf_nat])]
  have l : ∀ a b : N, like (natV a) (natV b) = .some (natV b) := by intro a b; cases b <;> rfl
  simp [binop, l, same_nat]
theorem ne_nat (a b : N) : op (n + 1) (rtMod al) "!=" (natV a) (natV b) = .some (.b !(decide (a = b))) := by
  rw [op_own (by unfold comparing; simp [typeOf_nat])]
  have l : ∀ a b : N, like (natV a) (natV b) = .some (natV b) := by intro a b; cases b <;> rfl
  simp [binop, l, same_nat]
theorem eq_int (a b : Z) : op (n + 1) (rtMod al) "==" (intV a) (intV b) = .some (.b (decide (a = b))) := by
  rw [op_own (by unfold comparing; simp [typeOf_int])]
  have l : ∀ a b : Z, like (intV a) (intV b) = .some (intV b) := by intro a b; cases b <;> rfl
  simp [binop, l, same_int]
theorem ne_int (a b : Z) : op (n + 1) (rtMod al) "!=" (intV a) (intV b) = .some (.b !(decide (a = b))) := by
  rw [op_own (by unfold comparing; simp [typeOf_int])]
  have l : ∀ a b : Z, like (intV a) (intV b) = .some (intV b) := by intro a b; cases b <;> rfl
  simp [binop, l, same_int]
/-! With a literal on one side, which is a `u64` or an `i64`. -/
theorem s_SmallK {k : Nat} (h : k < 2 ^ 64) : app (n + 1) (rtMod al) (.fn "N::Small") [.lit k] = .some (.o "N::Small" [("0", .i "u64" k)]) := by
  rw [app_static (by decide) rfl]; simp [static, like, num_nat h, tuple]
theorem eq_lit (a : N) {k : Nat} (h : k < 2 ^ 64) : op (n + 32) (rtMod al) "==" (natV a) (.lit k) = .some (.b (decide (a = .small k))) := by
  rw [op_call (f := "PartialEq<u64> for Nat::eq") (by cases a <;> rfl)]
  have : call (n + 31) (rtMod al) "PartialEq<u64> for Nat::eq" [natV a, .lit k] = .some (.b (decide (a = .small k))) := by
    start_ "PartialEq<u64> for Nat::eq"
    cases a <;> nats [binop, like, same, s_SmallK h]
  rw [this]; rfl

/-! ## Words -/

theorem to_wrapping_is {a : N} (ha : a.Ok) : call (n + 30) (rtMod al) "Nat::to_u64_wrapping" [natV a] = .some (.i "u64" a.toU64Wrapping) := by
  start_ "Nat::to_u64_wrapping"
  cases a with
  | small x => nats [N.toU64Wrapping]
  | big x =>
    have h : x ≠ 0 := by have : 2 ^ 64 ≤ x := ha; omega
    · have : words x = .i "u64" (x % 18446744073709551616 : Nat) :: words (x / 18446744073709551616) := by rw [words]; simp only [h, ite_false]
      nats [N.toU64Wrapping, bigU, this, HostRust.bigULowDigit, h, like]
theorem m_wrapping {a : N} (ha : a.Ok) : meth (n + 31) (rtMod al) (natV a) "to_u64_wrapping" "" [] = .some (.i "u64" a.toU64Wrapping) := by
  rw [meth_own (f := rust_rt_function "Nat::to_u64_wrapping") (by decide) (by rw [typeOf_nat]; rfl)]; exact to_wrapping_is ha
theorem to_u32_is {a : N} (ha : a.Ok) : call (n + 50) (rtMod al) "Nat::to_u32_wrapping" [natV a] = .some (.i "u32" ((a.toU64Wrapping % 2 ^ 32 : Nat) : Int)) := by
  start_ "Nat::to_u32_wrapping"; nats [m_wrapping ha, wrap, low, size]
theorem to_u16_is {a : N} (ha : a.Ok) : call (n + 50) (rtMod al) "Nat::to_u16_wrapping" [natV a] = .some (.i "u16" ((a.toU64Wrapping % 2 ^ 16 : Nat) : Int)) := by
  start_ "Nat::to_u16_wrapping"; nats [m_wrapping ha, wrap, low, size]
theorem to_u8_is {a : N} (ha : a.Ok) : call (n + 50) (rtMod al) "Nat::to_u8_wrapping" [natV a] = .some (.i "u8" ((a.toU64Wrapping % 2 ^ 8 : Nat) : Int)) := by
  start_ "Nat::to_u8_wrapping"; nats [m_wrapping ha, wrap, low, size]

/-! ## Places, and characters -/

theorem s_tryZ {t} {k : Int} : app (n + 1) (rtMod al) (.fn "usize::try_from") [.i t k] = .some (if fits "usize" k then .ok (.i "usize" k) else .err) := by
  rw [app_static (by decide) rfl]; simp [static]
theorem s_char {t} {k : Int} : app (n + 1) (rtMod al) (.fn "char::from_u32") [.i t k] = .some (if k.toNat.isValidChar ∧ 0 ≤ k then .some (.c (Char.ofNat k.toNat)) else .none) := by
  rw [app_static (by decide) rfl]; simp [static]
theorem to_usize_is {a : N} (ha : a.Ok) : call (n + 60) (rtMod al) "Nat::to_usize" [natV a] = .some (optV a.toU64 "usize") := by
  start_ "Nat::to_usize"
  cases a with
  | small x =>
    have ha : x < 2 ^ 64 := ha
    have g : fits "usize" (x : Int) = true := by rw [fits_z]; simp; omega
    nats [N.toU64, optV, s_tryZ, g]
  | big x => nats [N.toU64, optV]
theorem m_usize {a : N} (ha : a.Ok) : meth (n + 61) (rtMod al) (natV a) "to_usize" "" [] = .some (optV a.toU64 "usize") := by
  rw [meth_own (f := rust_rt_function "Nat::to_usize") (by decide) (by rw [typeOf_nat]; rfl)]; exact to_usize_is ha
theorem index_is {a : N} (ha : a.Ok) : call (n + 80) (rtMod al) "index" [natV a] = .some (.i "usize" (min a.val (2 ^ 64 - 1) : Nat)) := by
  start_ "index"
  cases a with
  | small x =>
    have hx : x < 2 ^ 64 := ha
    have : min x (2 ^ 64 - 1) = x := by omega
    nats [m_usize ha, N.toU64, optV, N.val, this]
  | big x =>
    have hx : 2 ^ 64 ≤ x := ha
    have : min x (2 ^ 64 - 1) = 2 ^ 64 - 1 := by omega
    nats [m_usize ha, N.toU64, optV, N.val, this]
theorem char_is {a : N} : call (n + 60) (rtMod al) "char_of_nat" [natV a] = .some (.c (charOfNat a)) := by
  start_ "char_of_nat"
  cases a with
  | small x =>
    by_cases h : x < 2 ^ 32
    · have g : fits "u32" (x : Int) = true := by simp [fits, low, size]; omega
      by_cases v : x.isValidChar <;> nats [charOfNat, N.toU64, optV, s_tryU32, s_char, g, HostRust.u32TryFrom, h, charFromU32, v]
    · have g : fits "u32" (x : Int) = false := by simp [fits, low, size]; omega
      nats [charOfNat, N.toU64, optV, s_tryU32, s_char, g, HostRust.u32TryFrom, h]
  | big x => nats [charOfNat, N.toU64, optV]

/-! ## To a string -/

theorem s_show {t} {k : Nat} : app (n + 1) (rtMod al) (.fn "fmt::Display::fmt") [.i t k, .unit] = .some (.s (Nat.repr k).toList) := by
  rw [app_static (by decide) rfl]; rfl
theorem s_showU {k : Nat} : app (n + 1) (rtMod al) (.fn "fmt::Display::fmt") [bigU k, .unit] = .some (.s (Nat.repr k).toList) := by
  rw [app_static (by decide) rfl]; rfl
theorem show_is (a : N) : call (n + 30) (rtMod al) "Display for Nat::fmt" [natV a, .unit] = .some (.s (natToString a).toList) := by
  start_ "Display for Nat::fmt"
  cases a <;> nats [natToString, s_show, s_showU]
end Leanto.Backend.Rust.Rt
