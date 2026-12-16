import Correctness.EndToEnd.JavaIndex

/-!
# Java's string order (link 4)

`string_lt` is `Rt.stringLt`: a walk over both strings' code points, the first difference
deciding, a proper prefix less. Lean's `String` order is the lexicographic order of the
character lists (`String.toList_lt_toList_iff`). Part of Correctness/EndToEnd/JavaPrims.lean's
table.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Correctness.Eval

/- source: runtime/java/leanto/rt/Rt.java
  public static boolean stringLt(String a, String b) {
    int i = 0;
    int j = 0;
    while (i < a.length() && j < b.length()) {
      int x = a.codePointAt(i);
      int y = b.codePointAt(j);
      if (x != y) return x < y;
      i += Character.charCount(x);
      j += Character.charCount(y);
    }
    return i >= a.length() && j < b.length();
  }
-/
-- model: in well-formed UTF-16 text (a Lean string's: its characters are Unicode scalar
-- values), `s.codePointAt(i)` at a code point boundary `i` is the code point there, and
-- `i + Character.charCount(x)` is the next boundary (javadoc of `String.codePointAt`,
-- `Character.charCount`); `i < s.length()` iff a code point remains. So the loop walks the two
-- code point sequences in step, as `jStringLtLoop`; `!=`, `<` on `int` compare the numbers.
def jStringLtLoop : List Int → List Int → Bool
  | x :: xs, y :: ys => if x ≠ y then decide (x < y) else jStringLtLoop xs ys
  | [], _ :: _ => true
  | _, _ => false

def JLStringLt : Prop := ∀ (a b : String) (v : Val), Ran .string_lt [.str a, .str b] v →
  v = .bool (jStringLtLoop (a.toList.map jCodePoint) (b.toList.map jCodePoint))

theorem jCodePoint_eq {x y : Char} : jCodePoint x = jCodePoint y ↔ x = y := by
  unfold jCodePoint
  constructor
  · intro h
    have : x.toNat = y.toNat := by exact_mod_cast h
    exact Char.ext (UInt32.toNat_inj.mp this)
  · rintro rfl; rfl

theorem jCodePoint_lt {x y : Char} : jCodePoint x < jCodePoint y ↔ x < y := by
  unfold jCodePoint
  rw [Int.ofNat_lt]
  exact (UInt32.lt_iff_toNat_lt).symm

theorem jStringLtLoop_eq (xs ys : List Char) :
    jStringLtLoop (xs.map jCodePoint) (ys.map jCodePoint) = decide (xs < ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [jStringLtLoop, List.not_lt_nil]
    | cons y ys => simp [jStringLtLoop, List.nil_lt_cons]
  | cons x xs ih =>
    cases ys with
    | nil => simp [jStringLtLoop, List.not_lt_nil]
    | cons y ys =>
      simp only [List.map_cons, jStringLtLoop]
      by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h rfl)), ih]
        apply decide_eq_decide.mpr
        rw [List.cons_lt_cons_iff]
        constructor
        · intro h; exact Or.inr ⟨rfl, h⟩
        · rintro (h | ⟨-, h⟩)
          · exact absurd h (Char.lt_irrefl x)
          · exact h
      · have hne : jCodePoint x ≠ jCodePoint y := fun h => hxy (jCodePoint_eq.mp h)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hne)]
        apply decide_eq_decide.mpr
        rw [jCodePoint_lt, List.cons_lt_cons_iff]
        constructor
        · exact Or.inl
        · rintro (h | ⟨h, -⟩)
          · exact h
          · exact absurd h hxy

theorem jlink_string_lt : JLStringLt := by
  intro a b v h
  rw [jfloat_out (fun _ _ _ => rfl) h, jStringLtLoop_eq]
  congr 1
  exact decide_eq_decide.mpr String.toList_lt_toList_iff.symm

end Correctness.EndToEnd
