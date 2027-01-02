import Leanto.Backend.Check.Code
/-!
# Whether two trees of generated code are one

By structural recursion, so that the kernel can work it out.
-/
namespace Leanto.Backend.Check.Code

mutual
def sameX : X → X → Bool
  | .id x, .id y | .str x, .str y | .sym x, .sym y | .cls x, .cls y => x == y
  | .int m s, .int n t => m == n && s == t
  | .chr m, .chr n => m == n
  | .un o a, .un p b | .kw o a, .kw p b | .cast o a, .cast p b => o == p && sameX a b
  | .mem a o, .mem b p => o == p && sameX a b
  | .bin o a b, .bin p a' b' => o == p && sameX a a' && sameX b b'
  | .cond a b c, .cond a' b' c' | .slice a b c, .slice a' b' c' => sameX a a' && sameX b b' && sameX c c'
  | .call f as, .call g bs => sameX f g && sameL as bs
  | .idx a b, .idx a' b' => sameX a a' && sameX b b'
  | .tup as, .tup bs | .arr as, .arr bs => sameL as bs
  | .new c as, .new d bs => c == d && sameL as bs
  | .dots a, .dots b | .isNull a, .isNull b => sameX a b
  | .obj c fs, .obj d gs => c == d && sameF fs gs
  | .isA a ts x, .isA b us y => ts == us && x == y && sameX a b
  | _, _ => false
def sameL : List X → List X → Bool
  | [], [] => true
  | a :: as, b :: bs => sameX a b && sameL as bs
  | _, _ => false
def sameF : List (String × X) → List (String × X) → Bool
  | [], [] => true
  | (f, a) :: as, (g, b) :: bs => f == g && sameX a b && sameF as bs
  | _, _ => false
end
mutual
theorem sameX_refl : ∀ a : X, sameX a a = true
  | .id _ | .str _ | .sym _ | .cls _ | .int .. | .chr _ => by simp [sameX]
  | .un _ a | .kw _ a | .cast _ a | .mem a _ | .dots a | .isNull a | .isA a _ _ => by simp [sameX, sameX_refl a]
  | .bin _ a b | .idx a b => by simp [sameX, sameX_refl a, sameX_refl b]
  | .cond a b c | .slice a b c => by simp [sameX, sameX_refl a, sameX_refl b, sameX_refl c]
  | .call f as => by simp [sameX, sameX_refl f, sameL_refl as]
  | .tup as | .arr as | .new _ as => by simp [sameX, sameL_refl as]
  | .obj _ fs => by simp [sameX, sameF_refl fs]
theorem sameL_refl : ∀ as : List X, sameL as as = true | [] => rfl | a :: as => by simp [sameL, sameX_refl a, sameL_refl as]
theorem sameF_refl : ∀ fs : List (String × X), sameF fs fs = true | [] => rfl | (_, a) :: as => by simp [sameF, sameX_refl a, sameF_refl as]
end
def sameO : Option X → Option X → Bool | none, none => true | some a, some b => sameX a b | _, _ => false

mutual
theorem sameX_eq : ∀ {a b : X}, sameX a b = true → a = b
  | .id _, b, h | .str _, b, h | .sym _, b, h | .cls _, b, h | .int .., b, h | .chr _, b, h => by cases b <;> simp_all [sameX]
  | .un _ a, b, h | .kw _ a, b, h | .cast _ a, b, h | .mem a _, b, h | .dots a, b, h | .isNull a, b, h | .isA a _ _, b, h => by
    cases b <;> simp only [sameX, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    simp [sameX_eq (a := a) (by first | exact h | exact h.2), h]
  | .bin _ a a', b, h => by
    cases b <;> simp only [sameX, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [h.1.1, sameX_eq h.1.2, sameX_eq h.2]
  | .idx a a', b, h => by
    cases b <;> simp only [sameX, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [sameX_eq h.1, sameX_eq h.2]
  | .cond a a' a'', b, h | .slice a a' a'', b, h => by
    cases b <;> simp only [sameX, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [sameX_eq h.1.1, sameX_eq h.1.2, sameX_eq h.2]
  | .call f as, b, h => by
    cases b <;> simp only [sameX, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [sameX_eq h.1, sameL_eq h.2]
  | .tup as, b, h | .arr as, b, h => by
    cases b <;> simp only [sameX, Bool.false_eq_true] at h
    rw [sameL_eq h]
  | .new _ as, b, h => by
    cases b <;> simp only [sameX, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [h.1, sameL_eq h.2]
  | .obj _ fs, b, h => by
    cases b <;> simp only [sameX, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [h.1, sameF_eq h.2]
theorem sameL_eq : ∀ {as bs : List X}, sameL as bs = true → as = bs
  | [], bs, h => by cases bs <;> simp_all [sameL]
  | a :: as, bs, h => by
    cases bs <;> simp only [sameL, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [sameX_eq h.1, sameL_eq h.2]
theorem sameF_eq : ∀ {as bs : List (String × X)}, sameF as bs = true → as = bs
  | [], bs, h => by cases bs <;> simp_all [sameF]
  | (f, a) :: as, bs, h => by
    cases bs <;> simp only [sameF, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [sameX_eq h.1.2, sameF_eq h.2, h.1.1]
end
theorem sameO_eq {a b : Option X} (h : sameO a b = true) : a = b := by
  cases a <;> cases b <;> simp only [sameO, Bool.false_eq_true] at h
  · rfl
  · rw [sameX_eq h]

mutual
/-- Two statements that are one, what they say of types included. -/
def oneS : S → S → Bool
  | .decl x t e, .decl y u f => x == y && t == u && sameO e f
  | .set x e, .set y f => x == y && sameX e f
  | .setF x f e, .setF y g e' => x == y && f == g && sameX e e'
  | .ret e, .ret f | .run e, .run f => sameX e f
  | .cont, .cont | .brk, .brk => true
  | .whileS p a, .whileS q b => sameX p q && oneSs a b
  | .setAt x i e, .setAt y j f => x == y && sameX i j && sameX e f
  | .block a, .block b | .loop a, .loop b => oneSs a b
  | .ifS p a b, .ifS q a' b' => sameX p q && oneSs a a' && oneSs b b'
  | .switch e cs none, .switch f cs' none => sameX e f && oneCs cs cs'
  | .switch e cs (some d), .switch f cs' (some d') => sameX e f && oneCs cs cs' && oneSs d d'
  | _, _ => false
def oneSs : List S → List S → Bool
  | [], [] => true
  | a :: as, b :: bs => oneS a b && oneSs as bs
  | _, _ => false
def oneCs : List (List X × Option String × List S) → List (List X × Option String × List S) → Bool
  | [], [] => true
  | (ls, y, a) :: as, (ks, z, b) :: bs => sameL ls ks && y == z && oneSs a b && oneCs as bs
  | _, _ => false
end
mutual
theorem oneS_eq : ∀ {a b : S}, oneS a b = true → a = b
  | .decl .., b, h => by
    cases b <;> simp only [oneS, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [h.1.1, h.1.2, sameO_eq h.2]
  | .set .., b, h => by
    cases b <;> simp only [oneS, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [h.1, sameX_eq h.2]
  | .setF .., b, h => by
    cases b <;> simp only [oneS, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [h.1.1, h.1.2, sameX_eq h.2]
  | .ret _, b, h | .run _, b, h => by cases b <;> simp only [oneS, Bool.false_eq_true] at h; rw [sameX_eq h]
  | .cont, b, h | .brk, b, h => by cases b <;> simp only [oneS, Bool.false_eq_true] at h; rfl
  | .whileS .., b, h => by
    cases b <;> simp only [oneS, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [sameX_eq h.1, oneSs_eq h.2]
  | .setAt .., b, h => by
    cases b <;> simp only [oneS, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [h.1.1, sameX_eq h.1.2, sameX_eq h.2]
  | .block _, b, h | .loop _, b, h => by cases b <;> simp only [oneS, Bool.false_eq_true] at h; rw [oneSs_eq h]
  | .ifS .., b, h => by
    cases b <;> simp only [oneS, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [sameX_eq h.1.1, oneSs_eq h.1.2, oneSs_eq h.2]
  | .switch _ _ none, b, h => by
    cases b with
    | switch _ _ d => cases d <;> simp only [oneS, Bool.and_eq_true, Bool.false_eq_true] at h; rw [sameX_eq h.1, oneCs_eq h.2]
    | _ => simp only [oneS, Bool.false_eq_true] at h
  | .switch _ _ (some _), b, h => by
    cases b with
    | switch _ _ d => cases d <;> simp only [oneS, Bool.and_eq_true, Bool.false_eq_true] at h; rw [sameX_eq h.1.1, oneCs_eq h.1.2, oneSs_eq h.2]
    | _ => simp only [oneS, Bool.false_eq_true] at h
theorem oneSs_eq : ∀ {a b : List S}, oneSs a b = true → a = b
  | [], b, h => by cases b <;> simp only [oneSs, Bool.false_eq_true] at h; rfl
  | _ :: _, b, h => by
    cases b <;> simp only [oneSs, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [oneS_eq h.1, oneSs_eq h.2]
theorem oneCs_eq : ∀ {a b : List (List X × Option String × List S)}, oneCs a b = true → a = b
  | [], b, h => by cases b <;> simp only [oneCs, Bool.false_eq_true] at h; rfl
  | (_, _, _) :: _, b, h => by
    cases b <;> simp only [oneCs, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [sameL_eq h.1.1.1, h.1.1.2, oneSs_eq h.1.2, oneCs_eq h.2]
end

end Leanto.Backend.Check.Code
