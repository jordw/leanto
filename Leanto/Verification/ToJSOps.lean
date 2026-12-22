import Leanto.Verification.ToJSRep
/-! What the operations' proofs need in every language. -/
namespace Leanto.Verification.ToJS
open Leanto.Verification Leanto.Core Correctness.Runtime

variable {D : Types}
variable [Lang]
set_option linter.unusedSectionVars false

theorem rep_nat {v w} (h : Rep D .nat v w) : ∃ n : Nat, v = .nat n ∧ w = Lang.nat n := by cases h; exact ⟨_, rfl, rfl⟩
theorem rep_int {v w} (h : Rep D .int v w) : ∃ n, v = .int n ∧ w = Lang.int n := by cases h; exact ⟨_, rfl, rfl⟩
theorem rep_str {v w} (h : Rep D .str v w) : ∃ s, v = .str s ∧ w = .str s := by cases h; exact ⟨_, rfl, rfl⟩
theorem rep_char {v w} (h : Rep D .char v w) : ∃ n : Nat, v = .nat n ∧ w = .num n ∧ n.isValidChar := by
  cases h with | char h => exact ⟨_, rfl, rfl, h⟩
theorem rep_arr {t v w} (h : Rep D (.arr t) v w) :
    ∃ xs js, v = .arr xs ∧ w = .arr js ∧ RepL D (List.replicate xs.length t) xs js := by
  cases h with | arr h => exact ⟨_, _, rfl, rfl, h⟩
theorem rep_u {k v w} (h : Rep D (.u k) v w) : ∃ n : Nat, v = .nat n ∧ n < 2 ^ k ∧ w = Lang.u k n := by
  cases h with | u h => exact ⟨_, rfl, h, rfl⟩

theorem repL0 {vs js} (h : RepL D [] vs js) : vs = [] ∧ js = [] := by cases h; exact ⟨rfl, rfl⟩
theorem repL1 {a vs js} (h : RepL D [a] vs js) : ∃ v j, vs = [v] ∧ js = [j] ∧ Rep D a v j := by
  cases h with | cons h t => cases t; exact ⟨_, _, rfl, rfl, h⟩
theorem repL2 {a b vs js} (h : RepL D [a, b] vs js) :
    ∃ v j v' j', vs = [v, v'] ∧ js = [j, j'] ∧ Rep D a v j ∧ Rep D b v' j' := by
  cases h with | cons h t => obtain ⟨_, _, rfl, rfl, h'⟩ := repL1 t; exact ⟨_, _, _, _, rfl, rfl, h, h'⟩
theorem repL3 {a b c vs js} (h : RepL D [a, b, c] vs js) :
    ∃ v j v' j' v'' j'', vs = [v, v', v''] ∧ js = [j, j', j''] ∧ Rep D a v j ∧ Rep D b v' j' ∧ Rep D c v'' j'' := by
  cases h with | cons h t => obtain ⟨_, _, _, _, rfl, rfl, h', h''⟩ := repL2 t; exact ⟨_, _, _, _, _, _, rfl, rfl, h, h', h''⟩

theorem rep_bool (b : Bool) : Rep D boolTy (vBool b) (.bool b) := by
  cases b
  · exact .data (l := "Bool") (d := boolDef) (t := 0) (c := "false") (fs := []) (by simp [Types.get]) rfl .nil
  · exact .data (l := "Bool") (d := boolDef) (t := 1) (c := "true") (fs := []) (by simp [Types.get]) rfl .nil

/-! ## Arrays and lists -/

theorem replicate_push {t : Ty} {xs js x j} (h : RepL D (List.replicate xs.length t) xs js) (hx : Rep D t x j) :
    RepL D (List.replicate (xs ++ [x]).length t) (xs ++ [x]) (js ++ [j]) := by
  induction xs generalizing js with
  | nil => cases h; exact .cons hx .nil
  | cons a xs ih => cases h with | cons h1 h2 => exact .cons h1 (ih h2)

theorem replicate_set {t : Ty} {xs js x j} (h : RepL D (List.replicate xs.length t) xs js) (hx : Rep D t x j) :
    ∀ i, RepL D (List.replicate (xs.set i x).length t) (xs.set i x) (js.set i j) := by
  induction xs generalizing js with
  | nil => intro i; cases h; exact .nil
  | cons a xs ih =>
    cases h with
    | cons h1 h2 =>
      intro i
      cases i with
      | zero => simpa [List.replicate_succ] using RepL.cons hx h2
      | succ i => exact .cons h1 (ih h2 i)

theorem replicate_append {t : Ty} {xs js ys ks} (h : RepL D (List.replicate xs.length t) xs js)
    (h' : RepL D (List.replicate ys.length t) ys ks) : RepL D (List.replicate (xs ++ ys).length t) (xs ++ ys) (js ++ ks) := by
  induction xs generalizing js with
  | nil => cases h; simpa using h'
  | cons a xs ih => cases h with | cons h1 h2 => exact .cons h1 (ih h2)
theorem replicate_drop {t : Ty} {xs js} (h : RepL D (List.replicate xs.length t) xs js) :
    ∀ n, RepL D (List.replicate (xs.drop n).length t) (xs.drop n) (js.drop n) := by
  induction xs generalizing js with
  | nil => intro n; cases h; simpa using RepL.nil
  | cons a xs ih => cases h with | cons h1 h2 => intro n; cases n with | zero => exact .cons h1 h2 | succ n => exact ih h2 n
theorem replicate_take {t : Ty} {xs js} (h : RepL D (List.replicate xs.length t) xs js) :
    ∀ n, RepL D (List.replicate (xs.take n).length t) (xs.take n) (js.take n) := by
  induction xs generalizing js with
  | nil => intro n; cases h; simpa using RepL.nil
  | cons a xs ih => cases h with | cons h1 h2 => intro n; cases n with | zero => exact .nil | succ n => exact .cons h1 (ih h2 n)

theorem replicate_reverse {t : Ty} {xs js} (h : RepL D (List.replicate xs.length t) xs js) :
    RepL D (List.replicate xs.reverse.length t) xs.reverse js.reverse := by
  induction xs generalizing js with
  | nil => cases h; exact .nil
  | cons a xs ih => cases h with | cons h1 h2 => simpa only [List.reverse_cons] using replicate_push (ih h2) h1

theorem list_def {l t} (h : elemOf D l = some t) : D.get l = some (listDef t l) := by
  unfold elemOf at h; rw [typeAt_eq] at h
  cases hd : D.get l with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h; simp only at h
    split at h
    · split at h
      · rename_i he; cases h; exact congrArg some he
      · cases h
    · cases h

theorem rep_list {l : String} {t : Ty} (hd : D.get l = some (listDef t l)) : ∀ {v w xs}, v.list? = some xs → Rep D (.data l) v w →
    ∃ js, w.list? = some js ∧ RepL D (List.replicate xs.length t) xs js := by
  intro v
  induction v using V.list?.induct with
  | case1 =>
    intro w xs hx h
    simp [V.list?] at hx; subst hx
    cases h with
    | data h1 h2 h3 =>
      rw [hd] at h1; cases h1; simp [listDef] at h2; obtain ⟨rfl, rfl⟩ := h2; cases h3
      exact ⟨[], rfl, .nil⟩
  | case2 x tl ih =>
    intro w xs hx h
    simp only [V.list?, Option.map_eq_some_iff] at hx
    obtain ⟨ys, hy, rfl⟩ := hx
    cases h with
    | data h1 h2 h3 =>
      rw [hd] at h1; cases h1; simp [listDef] at h2; obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨_, j, _, j', e1, rfl, a, b⟩ := repL2 h3
      cases e1
      obtain ⟨js, hj, hr⟩ := ih hy b
      exact ⟨j :: js, by simp [listDef, build, J.list?, hj], .cons a hr⟩
  | case3 v h1 h2 => intro w xs hx; unfold V.list? at hx; split at hx <;> simp_all

theorem list_rep {l : String} {t : Ty} (hd : D.get l = some (listDef t l)) : ∀ {xs js}, RepL D (List.replicate xs.length t) xs js →
    Rep D (.data l) (vList xs) (jlist js) := by
  intro xs
  induction xs with
  | nil => intro js h; cases h; exact .data (fs := []) (c := "nil") hd rfl .nil
  | cons x xs ih =>
    intro js h
    cases h with
    | cons h1 h2 => exact .data (t := 1) (fs := [("head", t), ("tail", .data l)]) (c := "cons") hd rfl (.cons h1 (.cons (ih h2) .nil))

theorem list_of {t τ} (h : listOf D t = some τ) : ∃ l, τ = .data l ∧ D.get l = some (listDef t l) := by
  unfold listOf at h
  simp only [typeAt_eq] at h
  split at h
  · rename_i hd; cases h; exact ⟨_, rfl, hd⟩
  · cases h

/-! ## Characters -/

theorem valid_char (c : Char) : c.toNat.isValidChar := by
  have := TSString.char_valid c
  show c.val.toNat < 0xD800 ∨ (0xDFFF < c.val.toNat ∧ c.val.toNat < 0x110000)
  omega

theorem chars_list {v cs} (h : V.chars? v = some cs) : ∃ ns : List Nat, v.list? = some (ns.map .nat) ∧ cs = ns.map Char.ofNat := by
  induction v using V.chars?.induct generalizing cs with
  | case1 => simp [V.chars?] at h; subst h; exact ⟨[], rfl, rfl⟩
  | case2 n t ih =>
    simp only [V.chars?, Option.map_eq_some_iff] at h
    obtain ⟨ds, hd, rfl⟩ := h
    obtain ⟨ns, a, b⟩ := ih hd
    exact ⟨n :: ns, by simp [V.list?, a], by simp [b]⟩
  | case3 v h1 h2 => unfold V.chars? at h; split at h <;> simp_all

theorem nums_rep {ns js} (h : RepL D (List.replicate (ns.map V.nat).length .char) (ns.map V.nat) js) :
    J.nums? js = some ns ∧ ns.all (fun n => decide n.isValidChar) = true := by
  induction ns generalizing js with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons n ns ih =>
    cases h with
    | cons h1 h2 =>
      obtain ⟨m, e, rfl, hv⟩ := rep_char h1
      cases e
      have := ih h2
      exact ⟨by simp [J.nums?, this.1], by simp [hv]; simpa using this.2⟩

theorem enc_chars (cs : List Char) : (enc cs : V) = vList (cs.map fun c => .nat c.toNat) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (fun r => V.con 1 [.nat c.toNat, r]) ih

theorem chars_rep (cs : List Char) : RepL D (List.replicate (cs.map fun c => V.nat c.toNat).length .char)
    (cs.map fun c => V.nat c.toNat) (cs.map fun c => J.num c.toNat) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih => exact .cons (.char (valid_char c)) ih

theorem enc_strs (ss : List String) : (enc ss : V) = vList (ss.map .str) := enc_list ss

theorem strs_rep (ss : List String) : RepL D (List.replicate (ss.map V.str).length .str) (ss.map .str) (ss.map .str) := by
  induction ss with
  | nil => exact .nil
  | cons s ss ih => exact .cons .str ih

/-! ## Fixed widths -/

theorem width_le {w : Nat} (h : width w = true) : 0 < w ∧ w ≤ 64 := by simp [width] at h; omega

theorem sub_mod {a b k : Nat} (hb : b < 2 ^ k) : (((a : Int) - b) % 2 ^ k) = (((2 ^ k - b + a) % 2 ^ k : Nat) : Int) := by
  have h : ((2 ^ k - b + a : Nat) : Int) = ((a : Int) - b) + 2 ^ k := by
    rw [Int.natCast_add, Int.ofNat_sub (Nat.le_of_lt hb)]; push_cast; omega
  rw [Int.natCast_emod, h]; push_cast; simp

theorem shr_lt {a w : Nat} (k : Nat) (h : a < 2 ^ w) : a >>> k < 2 ^ w := by
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h

end Leanto.Verification.ToJS
