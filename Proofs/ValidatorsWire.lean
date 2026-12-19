import proposals.ValidatorsWire

/-! # Proofs: the proposed integer-field and frame spec (`proposals/ValidatorsWire.lean`) -/

namespace Examples.Validators.ProofWire
open Examples.Validators

theorem digitVal_eq (c : Char) : digitVal c = c.toNat - 48 := rfl

theorem digitsFrom_eq (cs : List Char) (n m : Nat) :
    digitsFrom n cs = some m ↔
      (∀ c ∈ cs, c.isDigit = true) ∧ m = cs.foldl (fun a c => 10 * a + (c.toNat - 48)) n := by
  induction cs generalizing n with
  | nil => simp only [digitsFrom, List.foldl_nil, List.not_mem_nil, false_imp_iff, implies_true, true_and, Option.some.injEq]; exact ⟨fun h => h.symm, fun h => h.symm⟩
  | cons c cs ih =>
    unfold digitsFrom
    by_cases h : c.isDigit = true
    · rw [if_pos h, ih, List.foldl_cons, digitVal_eq, Nat.mul_comm n 10]
      simp [h]
    · simp [h]

theorem parseMagnitude_eq (cs : List Char) (m : Int) :
    parseMagnitude cs = some m ↔
      (∀ c ∈ cs, c.isDigit = true) ∧ Spec.decimalValue cs ≤ 9223372036854775807 ∧
        m = (Spec.decimalValue cs : Int) := by
  unfold parseMagnitude
  by_cases hd : ∀ c ∈ cs, c.isDigit = true
  · have h := (digitsFrom_eq cs 0 _).2 ⟨hd, rfl⟩
    rw [h]
    simp only [Spec.decimalValue]
    by_cases hle : cs.foldl (fun n c => 10 * n + (c.toNat - 48)) 0 ≤ 9223372036854775807
    · rw [if_pos hle]
      exact ⟨fun h => ⟨hd, hle, (Option.some.inj h).symm⟩, fun h => by rw [h.2.2]⟩
    · simp [hle, hd]
  · have h : digitsFrom 0 cs = none := by
      cases h : digitsFrom 0 cs with
      | none => rfl
      | some n => exact absurd ((digitsFrom_eq cs 0 n).1 h).1 hd
    rw [h]; simp [hd]

theorem dash_not_digit : ('-' : Char).isDigit = false := by decide

theorem parseInt64_eq (s : String) (v : Int) :
    parseInt64 s = some v ↔
    ∃ (neg : Bool) (ds : List Char), ds ≠ [] ∧ (∀ c ∈ ds, c.isDigit = true) ∧
      s.toList = (if neg then '-' :: ds else ds) ∧ Spec.decimalValue ds ≤ 9223372036854775807 ∧
      v = (if neg then -(Spec.decimalValue ds : Int) else (Spec.decimalValue ds : Int)) := by
  unfold parseInt64
  generalize s.toList = l
  rcases l with _ | ⟨c, rest⟩
  · simp only [reduceCtorEq, false_iff]
    rintro ⟨neg, ds, hne, -, h, -⟩
    cases neg <;> simp_all
  · by_cases hc : c = '-'
    · subst hc
      simp only [if_true]
      cases rest with
      | nil =>
        simp only [List.isEmpty_nil, if_true, reduceCtorEq, false_iff]
        rintro ⟨neg, ds, hne, hd, h, -⟩
        cases neg
        · simp at h; subst h; simp at hd
        · simp at h; exact hne h
      | cons r rs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
        constructor
        · intro h
          cases hm : parseMagnitude (r :: rs) with
          | none => rw [hm] at h; simp at h
          | some m =>
            rw [hm] at h
            have h' : -m = v := Option.some.inj h
            obtain ⟨hd, hle, hm'⟩ := (parseMagnitude_eq _ _).1 hm
            exact ⟨true, r :: rs, by simp, hd, rfl, hle, by simp [← h', hm']⟩
        · rintro ⟨neg, ds, hne, hd, h, hle, hv⟩
          cases neg
          · simp at h; subst h; have := hd '-' (by simp); rw [dash_not_digit] at this; simp at this
          · simp at h; subst h
            have := (parseMagnitude_eq (r :: rs) (Spec.decimalValue (r :: rs) : Int)).2 ⟨hd, hle, rfl⟩
            rw [this]; simp [hv]
    · split
      · rename_i heq; simp at heq
      · rename_i heq; simp at heq; exact absurd heq.1 hc
      constructor
      · intro h
        obtain ⟨hd, hle, hv⟩ := (parseMagnitude_eq _ _).1 h
        exact ⟨false, c :: rest, by simp, hd, rfl, hle, by simp [hv]⟩
      · rintro ⟨neg, ds, hne, hd, h, hle, hv⟩
        cases neg
        · simp at h; subst h
          exact (parseMagnitude_eq _ _).2 ⟨hd, hle, by simpa using hv⟩
        · simp at h; exact absurd h.1 hc

theorem _root_.Examples.Validators.parseInt64Exact : Spec.parseInt64Exact := parseInt64_eq

theorem narrow_eq (f : Int → Bool) (lo hi : Int) (hf : ∀ v, f v = true ↔ lo ≤ v ∧ v ≤ hi)
    (s : String) (v : Int) :
    ((parseInt64 s).bind fun w => if f w then some w else none) = some v ↔
      parseInt64 s = some v ∧ lo ≤ v ∧ v ≤ hi := by
  cases h : parseInt64 s with
  | none => simp
  | some w =>
    simp only [Option.bind_some, Option.some.injEq]
    by_cases hw : f w = true
    · rw [if_pos hw, Option.some.injEq]
      have := (hf w).1 hw
      constructor
      · intro e; subst e; exact ⟨rfl, this⟩
      · intro e; exact e.1
    · rw [if_neg hw]
      have : ¬ (lo ≤ w ∧ w ≤ hi) := fun h => hw ((hf w).2 h)
      constructor
      · intro e; cases e
      · intro e; exact absurd (e.1 ▸ e.2) this

theorem _root_.Examples.Validators.parseNarrowExact : Spec.parseNarrowExact := by
  intro s v
  refine ⟨narrow_eq _ (-128) 127 ?_ s v, narrow_eq _ (-32768) 32767 ?_ s v,
    narrow_eq _ (-2147483648) 2147483647 ?_ s v⟩ <;>
  · intro w; simp [fitsI8, fitsI16, fitsI32]; omega

theorem _root_.Examples.Validators.signedByteWraps : Spec.signedByteWraps := by
  intro n; unfold signedByte; omega

theorem _root_.Examples.Validators.frameValidExact : Spec.frameValidExact := by
  intro count checksum payload
  simp only [frameValid, fitsI8, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

theorem _root_.Examples.Validators.wireCountFaithful : Spec.wireCountFaithful := by
  intro payload; unfold wireCount signedByte; omega

end Examples.Validators.ProofWire
