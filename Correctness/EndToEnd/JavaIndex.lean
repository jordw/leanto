import Correctness.EndToEnd.JavaMisc
import Correctness.EndToEnd.JavaSort

/-!
# Java index loops, `Array.eraseIdx!`, `Nat53` to `Nat` (link 4)

The lowering's index loops (`index_zero`, `index_add`, `index_lt`, `list_done`, `list_at`) use
an `int` index: `0`, `i + k`, `i < k`, `i >= xs.size()`, `xs.get(i)`. `array_erase_idx_bang`
is `Rt.eraseIdxBang`; `n53_to_nat` is `BigInteger.valueOf(a)` of the `long`. Part of
Correctness/EndToEnd/JavaPrims.lean's table.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Correctness.Eval

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> List<A> eraseIdxBang(List<A> xs, BigInteger i) {
    return i.compareTo(BigInteger.valueOf(xs.size())) < 0 ? eraseIdx(xs, i) : List.of();
  }
-/
def jEraseIdxBang (xs : List Val) (i : Nat) : List Val :=
  if jLt (bigCompareTo i (bigValueOf (jSize xs))) 0 then jEraseIdx xs i else jListOf

/-! ### The statements -/

def JLArrayEraseIdxBang : Prop := ∀ (a : Val) (xs : List Val) (i : Nat) (v : Val),
  (a = .array xs.toArray ∨ a = .list xs) → JHostLen xs.length →
  Ran .array_erase_idx_bang [a, .nat i] v → v = .array (jEraseIdxBang xs i).toArray

/-- The literal `0`. -/
def JLIndexZero : Prop := ∀ v, Ran .index_zero [] v → v = .nat 0

/-- `i + k` on `int`s, on indices whose sum is an `int`. -/
def JLIndexAdd : Prop := ∀ (i k : Nat) (v : Val), i + k ≤ 2147483647 →
  Ran .index_add [.nat i, .nat k] v → ∃ n : Nat, v = .nat n ∧ (n : Int) = jIAdd i k

def JLIndexLt : Prop := ∀ (i k : Nat) (v : Val), Ran .index_lt [.nat i, .nat k] v → v = .bool (jLt i k)

def JLListDone : Prop := ∀ (a : Val) (xs : List Val) (i : Nat) (v : Val),
  (a = .array xs.toArray ∨ a = .list xs) → Ran .list_done [a, .nat i] v → v = .bool (jGe i (jSize xs))

def JLListAt : Prop := ∀ (a : Val) (xs : List Val) (i : Nat) (v : Val),
  (a = .array xs.toArray ∨ a = .list xs) → Ran .list_at [a, .nat i] v → jGet? xs i = some v

def JLN53ToNat : Prop := ∀ (n : Nat) (v : Val), Ran .n53_to_nat [.nat n] v →
  ∃ m : Nat, v = .nat m ∧ (m : Int) = bigValueOf n

/-! ### The proofs -/

theorem jEraseIdx_lt {xs : List Val} {i : Nat} (hx : JHostLen xs.length) (hi : i < xs.length) :
    jEraseIdx xs i = xs.eraseIdx i := by
  unfold JHostLen at hx
  simp only [jEraseIdx, compare_ge, bigValueOf, jSize]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)), jIntValue_small (by omega) (by omega)]
  simp [frozen, jRemove, jArrayListCopy]

theorem jlink_array_erase_idx_bang : JLArrayEraseIdxBang := by
  rintro a xs i v ha hx ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have hv : v = .array (if i < xs.toArray.size then xs.toArray.eraseIdx! i else #[]) := by
    rcases ha with rfl | rfl
    all_goals
      unfold evalPrimArms at h; dsimp only [arrayOf, natOf] at h
      simp only [pure_bind] at h
      by_cases hk : i < xs.toArray.size
      · simp only [hk, ↓reduceIte] at h ⊢; exact (runM_pure_ok' h).1
      · simp only [hk, ↓reduceIte] at h ⊢; exact (runM_pure_ok' h).1
  rw [hv]
  congr 1
  unfold jEraseIdxBang
  rw [compare_lt]
  simp only [bigValueOf, jSize, List.size_toArray]
  by_cases hi : i < xs.length
  · simp only [hi, ↓reduceIte]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega)), jEraseIdx_lt hx hi]
    simp only [Array.eraseIdx!, List.size_toArray, hi, ↓reduceDIte, List.eraseIdx_toArray]
  · simp only [hi, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]
    rfl

theorem jlink_index_zero : JLIndexZero := fun _ h => jfloat_out (fun _ _ _ => rfl) h

theorem jlink_index_add : JLIndexAdd := by
  intro i k v hik h
  refine ⟨i + k, jfloat_out (fun _ _ _ => rfl) h, ?_⟩
  unfold jIAdd
  rw [jIntValue_small (by omega) (by omega)]
  simp

theorem jlink_index_lt : JLIndexLt := by
  intro i k v h
  rw [jfloat_out (fun _ _ _ => rfl) h]
  simp [jLt]

theorem jlink_list_done : JLListDone := by
  rintro a xs i v ha ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rcases ha with rfl | rfl
  all_goals
    unfold evalPrimArms at h; dsimp only [listOf, natOf] at h
    simp only [pure_bind] at h
    rw [(runM_pure_ok' h).1]
    simp [jGe, jSize]

theorem jlink_list_at : JLListAt := by
  rintro a xs i v ha ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rcases ha with rfl | rfl
  all_goals
    unfold evalPrimArms at h; dsimp only [listOf, natOf] at h
    simp only [pure_bind] at h
    unfold jGet?
    cases hx : xs[i]? with
    | none => rw [hx] at h; exact (runM_failWith_ne h).elim
    | some w => rw [hx] at h; exact congrArg some (runM_pure_ok' h).1.symm

theorem jlink_n53_to_nat : JLN53ToNat := fun n _ h => ⟨n, jfloat_out (fun _ _ _ => rfl) h, rfl⟩

end Correctness.EndToEnd
