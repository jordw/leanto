import Leanto.Verification.Plain
import Leanto.Verification.ToJSOps
import Leanto.Backend.Ruby.Ruby
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# Ruby: how it holds numbers, and its operations

`rbop` is trusted to be what `Leanto/Backend/Ruby/RbPrint.lean` writes for each operation. Every number is an
`Integer`, which has no limit; `Leanto/Backend/Ruby/Ruby.lean` has the functions of rt.rb that divide.
`rbOK`: each operation gives what the core's gives.
-/
namespace Leanto.Backend.Ruby
open Leanto.Verification Leanto.Core Correctness.Runtime.Ruby

/-! ## The operations -/

/-- The UTF-8 bytes of a character (RFC 3629). -/
def charBytes (n : Nat) : List Nat :=
  if n < 0x80 then [n]
  else if n < 0x800 then [0xc0 + n / 0x40, 0x80 + n % 0x40]
  else if n < 0x10000 then [0xe0 + n / 0x1000, 0x80 + n / 0x40 % 0x40, 0x80 + n % 0x40]
  else [0xf0 + n / 0x40000, 0x80 + n / 0x1000 % 0x40, 0x80 + n / 0x40 % 0x40, 0x80 + n % 0x40]
def bytes (s : List Char) : List Nat := s.flatMap fun c => charBytes c.toNat
/-- `a < b`, of two strings: the first byte that differs decides, or else the length. -/
def bytesLt : List Nat → List Nat → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: as, b :: bs => if a = b then bytesLt as bs else decide (a < b)

abbrev rbop := Leanto.Verification.Plain.plainOp
abbrev rbLang := Leanto.Verification.Plain.plainLang
abbrev rbOK := @Leanto.Verification.Plain.plainOK
/-! ## Strings in the order of their bytes are in the order of their characters -/

theorem bytes_lt {m n : Nat} (h : m < n) (hn : n < 0x110000) (r s : List Nat) :
    bytesLt (charBytes m ++ r) (charBytes n ++ s) = true ∧ bytesLt (charBytes n ++ s) (charBytes m ++ r) = false := by
  unfold charBytes
  repeat' split
  all_goals simp only [List.cons_append, List.nil_append, bytesLt]
  all_goals constructor <;> (repeat' split) <;> (try simp only [decide_eq_true_eq, decide_eq_false_iff_not]) <;> first | rfl | omega
theorem bytes_same (l r s : List Nat) : bytesLt (l ++ r) (l ++ s) = bytesLt r s := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [bytesLt, ih]

theorem bytesLt_eq (a b : List Char) : bytesLt (bytes a) (bytes b) = decide (a < b) := by
  have pos (n : Nat) : ∃ x l, charBytes n = x :: l := by
    unfold charBytes; repeat' split
    all_goals exact ⟨_, _, rfl⟩
  have lim (c : Char) : c.toNat < 0x110000 := by
    have := Correctness.Runtime.TSString.char_valid c
    show c.val.toNat < _; omega
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => obtain ⟨x, l, h⟩ := pos y.toNat; simp [bytes, h, bytesLt]
  | cons x xs ih =>
    cases b with
    | nil => simp [bytes, bytesLt]
    | cons y ys =>
      have hl : x < y ↔ x.toNat < y.toNat := by rw [Char.lt_def, UInt32.lt_iff_toNat_lt]; rfl
      have he : x = y ↔ x.toNat = y.toNat := ⟨congrArg _, fun h => Char.ext (UInt32.toNat_inj.mp h)⟩
      simp only [bytes, List.flatMap_cons]
      rcases Nat.lt_trichotomy x.toNat y.toNat with h | h | h
      · rw [(bytes_lt h (lim y) _ _).1]; exact (decide_eq_true (List.cons_lt_cons_iff.mpr (.inl (hl.mpr h)))).symm
      · rw [h, bytes_same]
        refine (ih ys).trans ?_
        rw [decide_eq_decide, List.cons_lt_cons_iff, hl, he]; simp [h]
      · rw [(bytes_lt h (lim x) _ _).2]
        refine (decide_eq_false ?_).symm
        rw [List.cons_lt_cons_iff, hl, he]; omega

theorem toNat_eq (a : Int) : (if a < 0 then 0 else a) = ((a.toNat : Nat) : Int) := by split <;> omega
theorem low_bits (w n : Nat) : (HostRbBitAnd (n : Int) (2 ^ w - 1)).toNat = n % 2 ^ w := by
  unfold HostRbBitAnd
  rw [Int.sub_add_cancel, show (2 : Int) ^ w = ((2 ^ w : Nat) : Int) by simp, ← Int.natCast_emod, Int.toNat_natCast]

end Leanto.Backend.Ruby
