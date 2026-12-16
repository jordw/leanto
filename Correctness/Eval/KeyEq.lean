import Leanto.IR.Value

/-!
# The evaluator's key equality is equality

`Key.beq` (Leanto/IR/Value.lean), the `BEq Key` of the evaluator's `Std.HashMap.Raw Key Val`
maps, is `true` exactly on equal keys: `LawfulBEq Key`, which the `Std.HashMap` lemmas
(`getElem?_insert`, `contains_insert`, ...) ask for. Its hash is then lawful too.
-/

namespace Correctness.Eval.KeyEq

open Leanto.IR.Eval

mutual
theorem eq_of_beq : ∀ a b : Key, Key.beq a b = true → a = b
  | .prod a b, .prod c d, h => by
    simp only [Key.beq, Bool.and_eq_true] at h
    rw [eq_of_beq a c h.1, eq_of_beq b d h.2]
  | .obj t c i fs, .obj t' c' i' fs', h => by
    simp only [Key.beq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [h1, h2, h3, eqFields_of_beq fs fs' h4]
  | .nat _, b, h | .int _, b, h | .uint .., b, h | .sint .., b, h | .bool _, b, h | .str _, b, h
  | .char _, b, h => by
    cases b <;> simp_all [Key.beq]
  | .prod .., .nat _, h => by simp [Key.beq] at h
  | .prod .., .int _, h => by simp [Key.beq] at h
  | .prod .., .uint .., h => by simp [Key.beq] at h
  | .prod .., .sint .., h => by simp [Key.beq] at h
  | .prod .., .bool _, h => by simp [Key.beq] at h
  | .prod .., .str _, h => by simp [Key.beq] at h
  | .prod .., .char _, h => by simp [Key.beq] at h
  | .prod .., .obj .., h => by simp [Key.beq] at h
  | .obj .., .nat _, h => by simp [Key.beq] at h
  | .obj .., .int _, h => by simp [Key.beq] at h
  | .obj .., .uint .., h => by simp [Key.beq] at h
  | .obj .., .sint .., h => by simp [Key.beq] at h
  | .obj .., .bool _, h => by simp [Key.beq] at h
  | .obj .., .str _, h => by simp [Key.beq] at h
  | .obj .., .char _, h => by simp [Key.beq] at h
  | .obj .., .prod .., h => by simp [Key.beq] at h
theorem eqFields_of_beq : ∀ a b : List (String × Key), Key.beqFields a b = true → a = b
  | [], [], _ => rfl
  | (n, k) :: r, (n', k') :: r', h => by
    simp only [Key.beqFields, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, eq_of_beq k k' h.1.2, eqFields_of_beq r r' h.2]
  | [], _ :: _, h => by simp [Key.beqFields] at h
  | _ :: _, [], h => by simp [Key.beqFields] at h
end

mutual
theorem beq_refl : ∀ a : Key, Key.beq a a = true
  | .prod a b => by simp [Key.beq, beq_refl a, beq_refl b]
  | .obj t c i fs => by simp [Key.beq, Key.beqFields_refl fs]
  | .nat _ | .int _ | .uint .. | .sint .. | .bool _ | .str _ | .char _ => by simp [Key.beq]
theorem Key.beqFields_refl : ∀ a : List (String × Key), Key.beqFields a a = true
  | [] => rfl
  | (n, k) :: r => by simp [Key.beqFields, beq_refl k, Key.beqFields_refl r]
end

instance : LawfulBEq Key where
  eq_of_beq {a b} h := eq_of_beq a b h
  rfl {a} := beq_refl a

instance : LawfulHashable Key where
  hash_eq {a b} h := by rw [eq_of_beq a b h]

end Correctness.Eval.KeyEq
