/-!
# `String.splitOn` as a list-level specification

Pure-Lean proof that `String.splitOn` on a non-empty separator splits at the
leftmost non-overlapping occurrences (`spl`), used by `Leanto/Core/Strings.lean`.
-/
namespace Leanto.Core.Str

/-- UTF-8 byte length of a character list. -/
def utf8Len : List Char → Nat
  | [] => 0
  | c :: cs => c.utf8Size + utf8Len cs

theorem utf8Len_append (xs ys : List Char) : utf8Len (xs ++ ys) = utf8Len xs + utf8Len ys := by
  induction xs with
  | nil => simp [utf8Len]
  | cons c cs ih => simp [utf8Len, ih, Nat.add_assoc]

theorem utf8Len_snoc (xs : List Char) (c : Char) : utf8Len (xs ++ [c]) = utf8Len xs + c.utf8Size := by
  simp [utf8Len_append, utf8Len]

theorem utf8Len_pos {xs : List Char} (h : xs ≠ []) : 0 < utf8Len xs := by
  cases xs with
  | nil => exact absurd rfl h
  | cons c _ => have := Char.utf8Size_pos c; simp [utf8Len]; omega

theorem size_ofList (xs : List Char) : (String.ofList xs).utf8ByteSize = utf8Len xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have h : String.ofList (c :: cs) = String.singleton c ++ String.ofList cs := by
      apply String.toList_injective; simp
    rw [h, String.utf8ByteSize_append, String.utf8ByteSize_singleton, ih, utf8Len]

private theorem raw_add (i : Nat) (c : Char) : (⟨i⟩ : String.Pos.Raw) + c = ⟨i + c.utf8Size⟩ := rfl

private theorem go₂_mid (mid rest : List Char) : ∀ i : Nat,
    String.Pos.Raw.extract.go₂ (mid ++ rest) ⟨i⟩ ⟨i + utf8Len mid⟩ = mid := by
  induction mid with
  | nil =>
    intro i
    cases rest <;> simp [String.Pos.Raw.extract.go₂, utf8Len]
  | cons c mid ih =>
    intro i
    have hpos := Char.utf8Size_pos c
    have hne : ¬ ((⟨i⟩ : String.Pos.Raw) = ⟨i + utf8Len (c :: mid)⟩) := by
      intro h; have := congrArg String.Pos.Raw.byteIdx h; simp [utf8Len] at this; omega
    simp only [List.cons_append, String.Pos.Raw.extract.go₂, hne, ↓reduceIte, raw_add]
    rw [show i + utf8Len (c :: mid) = (i + c.utf8Size) + utf8Len mid by simp [utf8Len]; omega, ih]

private theorem go₁_mid (pre mid rest : List Char) : ∀ i : Nat,
    String.Pos.Raw.extract.go₁ (pre ++ mid ++ rest) ⟨i⟩ ⟨i + utf8Len pre⟩ ⟨i + utf8Len pre + utf8Len mid⟩ = mid := by
  induction pre with
  | nil =>
    intro i
    simp only [List.nil_append, utf8Len, Nat.add_zero]
    cases mid with
    | nil => cases rest <;> simp [String.Pos.Raw.extract.go₁, String.Pos.Raw.extract.go₂, utf8Len]
    | cons c mid =>
      simp only [List.cons_append, String.Pos.Raw.extract.go₁, ↓reduceIte]
      exact go₂_mid (c :: mid) rest i
  | cons c pre ih =>
    intro i
    have hpos := Char.utf8Size_pos c
    have hne : ¬ ((⟨i⟩ : String.Pos.Raw) = ⟨i + utf8Len (c :: pre)⟩) := by
      intro h; have := congrArg String.Pos.Raw.byteIdx h; simp [utf8Len] at this; omega
    simp only [List.cons_append, String.Pos.Raw.extract.go₁, hne, ↓reduceIte, raw_add]
    rw [show i + utf8Len (c :: pre) = (i + c.utf8Size) + utf8Len pre by simp [utf8Len]; omega, ih]

theorem ofList_extract_mid (pre mid rest : List Char) :
    String.Pos.Raw.extract (String.ofList (pre ++ mid ++ rest)) ⟨utf8Len pre⟩
      ⟨utf8Len pre + utf8Len mid⟩ = String.ofList mid := by
  cases mid with
  | nil => simp [String.Pos.Raw.extract, utf8Len]
  | cons c mid =>
    have hpos : 0 < utf8Len (c :: mid) := utf8Len_pos (List.cons_ne_nil _ _)
    unfold String.Pos.Raw.extract
    have hge : ¬ ((⟨utf8Len pre⟩ : String.Pos.Raw).byteIdx ≥ (⟨utf8Len pre + utf8Len (c :: mid)⟩ : String.Pos.Raw).byteIdx) := by
      simp; omega
    simp only [hge, ↓reduceIte, String.toList_ofList]
    have h := go₁_mid pre (c :: mid) rest 0
    simp only [Nat.zero_add] at h
    exact congrArg String.ofList h

private theorem getAux_at_boundary (pre cs : List Char) : ∀ i : Nat,
    String.Pos.Raw.utf8GetAux (pre ++ cs) ⟨i⟩ ⟨i + utf8Len pre⟩ = cs.headD default := by
  induction pre with
  | nil =>
    intro i
    cases cs <;> simp [String.Pos.Raw.utf8GetAux, utf8Len]
  | cons c pre ih =>
    intro i
    have hpos := Char.utf8Size_pos c
    have hne : ¬ ((⟨i⟩ : String.Pos.Raw) = ⟨i + utf8Len (c :: pre)⟩) := by
      intro h; have := congrArg String.Pos.Raw.byteIdx h; simp [utf8Len] at this; omega
    simp only [List.cons_append, String.Pos.Raw.utf8GetAux, hne, ↓reduceIte, raw_add]
    rw [show i + utf8Len (c :: pre) = (i + c.utf8Size) + utf8Len pre by simp [utf8Len]; omega]
    exact ih _

theorem get_at_boundary (pre : List Char) (c : Char) (rest : List Char) :
    String.Pos.Raw.get (String.ofList (pre ++ c :: rest)) ⟨utf8Len pre⟩ = c := by
  have h := getAux_at_boundary pre (c :: rest) 0
  rw [Nat.zero_add] at h
  unfold String.Pos.Raw.get
  rw [String.toList_ofList]
  exact h

/-! ## The list-level spec of `splitOn`: leftmost non-overlapping occurrences -/

/-- `acc` (reversed) is the part being built; `w` is what is left. At each position, if the
pattern is a prefix of what is left it ends the part and is skipped, else the next character
joins the part. -/
def spl (ps : List Char) (acc w : List Char) : List (List Char) :=
  if _h : ps ≠ [] ∧ ps.isPrefixOf w = true then acc.reverse :: spl ps [] (w.drop ps.length)
  else match w with
    | [] => [acc.reverse]
    | c :: w' => spl ps (c :: acc) w'
termination_by w.length
decreasing_by
  · obtain ⟨hne, hp⟩ := _h
    have h1 := (List.isPrefixOf_iff_prefix.1 hp).length_le
    have h2 : 0 < ps.length := List.length_pos_iff.2 hne
    simp only [List.length_drop]; omega
  · simp

theorem spl_short (ps : List Char) : ∀ (w acc : List Char), w.length < ps.length →
    spl ps acc w = [acc.reverse ++ w]
  | [], acc, _ => by rw [spl]; simp
  | c :: w', acc, h => by
    rw [spl]
    have : ¬ (ps ≠ [] ∧ ps.isPrefixOf (c :: w') = true) := by
      rintro ⟨-, hp⟩
      have := (List.isPrefixOf_iff_prefix.1 hp).length_le
      simp only [List.length_cons] at this h; omega
    simp only [this, ↓reduceDIte]
    rw [spl_short ps w' (c :: acc) (by simp at h; omega)]
    simp

theorem spl_hit (ps t acc : List Char) (hne : ps ≠ []) :
    spl ps acc (ps ++ t) = acc.reverse :: spl ps [] t := by
  rw [spl]
  have : ps ≠ [] ∧ ps.isPrefixOf (ps ++ t) = true :=
    ⟨hne, List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)⟩
  rw [dite_eq_left this, List.drop_left' rfl]

theorem spl_miss (ps : List Char) (c : Char) (w acc : List Char)
    (h : ¬ (ps ≠ [] ∧ ps.isPrefixOf (c :: w) = true)) :
    spl ps acc (c :: w) = spl ps (c :: acc) w := by
  rw [spl]; simp only [h, ↓reduceDIte]

private theorem splitAux (ps : List Char) (hps : ps ≠ []) : ∀ (n : Nat) (A u m m' t : List Char) (r : List String),
    ps = m ++ m' → m' ≠ [] →
    (m.length + t.length) * (ps.length + 1) + (ps.length - m.length) < n →
    String.splitOnAux (String.ofList (A ++ u ++ m ++ t)) (String.ofList ps) ⟨utf8Len A⟩
      ⟨utf8Len (A ++ u ++ m)⟩ ⟨utf8Len m⟩ r =
    r.reverse ++ (spl ps u.reverse (m ++ t)).map String.ofList := by
  intro n
  induction n with
  | zero => intro A u m m' t r _ _ h; omega
  | succ n ih =>
    intro A u m m' t r hps' hm' hn
    rw [String.splitOnAux]
    cases t with
    | nil =>
      have hend : (⟨utf8Len (A ++ u ++ m)⟩ : String.Pos.Raw).atEnd (String.ofList (A ++ u ++ m ++ [])) = true := by
        show decide _ = true
        simp [size_ofList, utf8Len_append]
      rw [hend]
      simp only [↓reduceIte]
      have hlen : m.length < ps.length := by
        rw [hps']; cases m' with
        | nil => exact absurd rfl hm'
        | cons => simp
      simp only [List.append_nil]
      rw [spl_short ps m u.reverse hlen]
      have hex := ofList_extract_mid A (u ++ m) []
      simp only [List.append_nil, List.append_assoc] at hex ⊢
      rw [utf8Len_append A (u ++ m), hex]
      simp
    | cons c t' =>
      obtain ⟨x, m1, rfl⟩ : ∃ x m1, m' = x :: m1 := by
        cases m' with
        | nil => exact absurd rfl hm'
        | cons x m1 => exact ⟨x, m1, rfl⟩
      have hsz : (String.ofList (A ++ u ++ m ++ c :: t')).utf8ByteSize = utf8Len (A ++ u ++ m) + utf8Len (c :: t') := by
        rw [size_ofList, utf8Len_append]
      have hnend : (⟨utf8Len (A ++ u ++ m)⟩ : String.Pos.Raw).atEnd (String.ofList (A ++ u ++ m ++ c :: t')) = false := by
        show decide _ = false
        rw [hsz]
        have := utf8Len_pos (xs := c :: t') (List.cons_ne_nil _ _)
        simp; omega
      rw [hnend]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hgs : String.Pos.Raw.get (String.ofList (A ++ u ++ m ++ c :: t')) ⟨utf8Len (A ++ u ++ m)⟩ = c :=
        get_at_boundary (A ++ u ++ m) c t'
      have hgp : String.Pos.Raw.get (String.ofList ps) ⟨utf8Len m⟩ = x := by
        rw [hps']; exact get_at_boundary m x m1
      rw [hgs, hgp]
      by_cases hcx' : c = x
      · subst hcx'
        simp only [beq_self_eq_true, ↓reduceIte]
        have hn1 : String.Pos.Raw.next (String.ofList (A ++ u ++ m ++ c :: t')) ⟨utf8Len (A ++ u ++ m)⟩
            = ⟨utf8Len (A ++ u ++ (m ++ [c]))⟩ := by
          unfold String.Pos.Raw.next
          rw [hgs, ← List.append_assoc (A ++ u), utf8Len_snoc]; rfl
        have hn2 : String.Pos.Raw.next (String.ofList ps) ⟨utf8Len m⟩ = ⟨utf8Len (m ++ [c])⟩ := by
          unfold String.Pos.Raw.next
          rw [hgp, utf8Len_snoc]; rfl
        rw [hn1, hn2]
        have hxs : A ++ u ++ m ++ c :: t' = A ++ u ++ (m ++ [c]) ++ t' := by simp
        by_cases hm1 : m1 = []
        · subst hm1
          have hat : String.Pos.Raw.atEnd (String.ofList ps) ⟨utf8Len (m ++ [c])⟩ = true := by
            show decide _ = true
            rw [size_ofList, hps']; simp
          rw [hat]
          simp only [↓reduceIte]
          have hex := ofList_extract_mid A u (m ++ [c] ++ t')
          have hun : (⟨utf8Len (A ++ u ++ (m ++ [c]))⟩ : String.Pos.Raw).unoffsetBy ⟨utf8Len (m ++ [c])⟩
              = ⟨utf8Len A + utf8Len u⟩ := by
            show (⟨_ - _⟩ : String.Pos.Raw) = _
            congr 1
            simp only [utf8Len_append]; omega
          rw [hun]
          have hxs'' : A ++ u ++ m ++ c :: t' = A ++ u ++ (m ++ c :: t') := by simp
          rw [hxs'']
          have hex2 : String.Pos.Raw.extract (String.ofList (A ++ u ++ (m ++ c :: t'))) ⟨utf8Len A⟩
              ⟨utf8Len A + utf8Len u⟩ = String.ofList u := by
            have e : A ++ u ++ (m ++ [c] ++ t') = A ++ u ++ (m ++ c :: t') := by simp
            rw [e] at hex
            exact hex
          rw [hex2]
          have hA : A ++ u ++ ps = A ++ u ++ (m ++ [c]) := by rw [hps']
          have key := ih (A ++ u ++ ps) [] [] ps t' (String.ofList u :: r) (by simp) hps (by
            simp only [List.length_nil, Nat.zero_add, Nat.sub_zero]
            simp only [List.length_cons] at hn
            have h3 : t'.length * (ps.length + 1) + ps.length < (m.length + (t'.length + 1)) * (ps.length + 1) + (ps.length - m.length) := by
              have : (m.length + (t'.length + 1)) * (ps.length + 1) = t'.length * (ps.length + 1) + (m.length + 1) * (ps.length + 1) := by
                rw [← Nat.add_mul]; congr 1; omega
              rw [this]
              have : (m.length + 1) * (ps.length + 1) ≥ ps.length + 1 := Nat.le_mul_of_pos_left _ (by omega)
              omega
            omega)
          have e1 : A ++ u ++ ps ++ [] ++ [] ++ t' = A ++ u ++ (m ++ c :: t') := by rw [hps']; simp
          rw [e1, hA, List.append_nil, List.append_nil] at key
          simp only [utf8Len] at key
          have hsp : m ++ c :: t' = ps ++ t' := by rw [hps']; simp
          have hspl : spl ps u.reverse (m ++ c :: t') = u :: spl ps [] t' := by
            rw [hsp, spl_hit ps t' _ hps, List.reverse_reverse]
          rw [hspl]
          show String.splitOnAux _ _ _ _ ⟨0⟩ _ = _
          rw [key]
          simp
        · have hat : String.Pos.Raw.atEnd (String.ofList ps) ⟨utf8Len (m ++ [c])⟩ = false := by
            show decide _ = false
            have h2 := utf8Len_pos hm1
            rw [utf8Len_snoc, size_ofList, hps', utf8Len_append, utf8Len]
            simp only [ge_iff_le, decide_eq_false_iff_not, Nat.not_le]
            omega
          rw [hat]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hxs]
          have := ih A u (m ++ [c]) m1 t' r (by rw [hps']; simp) hm1 (by
            have e : (m ++ [c]).length + t'.length = m.length + (c :: t').length := by simp; omega
            have hl : ps.length = m.length + 1 + m1.length := by rw [hps']; simp; omega
            have h1 : 0 < m1.length := List.length_pos_iff.2 hm1
            rw [e]
            simp only [List.length_append, List.length_cons, List.length_nil]
            simp only [List.length_cons] at hn
            omega)
          rw [this]
          have : m ++ c :: t' = (m ++ [c]) ++ t' := by simp
          rw [this]
      · have hne : (c == x) = false := by simpa using hcx'
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨x0, w', hw1⟩ : ∃ x0 w', m ++ c :: t' = x0 :: w' := by
          cases m with
          | nil => exact ⟨c, t', rfl⟩
          | cons y m2 => exact ⟨y, m2 ++ c :: t', rfl⟩
        have hxs : A ++ u ++ m ++ c :: t' = A ++ u ++ x0 :: w' := by rw [← hw1]; simp
        have hch := get_at_boundary (A ++ u) x0 w'
        have hun : (⟨utf8Len (A ++ u ++ m)⟩ : String.Pos.Raw).unoffsetBy ⟨utf8Len m⟩
            = ⟨utf8Len (A ++ u)⟩ := by
          show (⟨_ - _⟩ : String.Pos.Raw) = _
          congr 1
          simp only [utf8Len_append]; omega
        rw [hun]
        have hnx : String.Pos.Raw.next (String.ofList (A ++ u ++ m ++ c :: t')) ⟨utf8Len (A ++ u)⟩
            = ⟨utf8Len (A ++ (u ++ [x0]) ++ [])⟩ := by
          unfold String.Pos.Raw.next
          rw [hxs, hch, List.append_nil, ← List.append_assoc, utf8Len_snoc]; rfl
        rw [hnx]
        have hnp : ¬ (ps ≠ [] ∧ ps.isPrefixOf (x0 :: w') = true) := by
          rintro ⟨-, hp⟩
          have hpre := List.isPrefixOf_iff_prefix.1 hp
          rw [← hw1, hps'] at hpre
          have := (List.prefix_append_right_inj m).1 hpre
          rw [List.cons_prefix_cons] at this
          exact hcx' this.1.symm
        have hspl : spl ps u.reverse (m ++ c :: t') = spl ps (u ++ [x0]).reverse ([] ++ w') := by
          rw [hw1, spl_miss ps x0 w' _ hnp]; simp
        rw [hspl]
        have key := ih A (u ++ [x0]) [] ps w' r (by simp) hps (by
          have hlw : w'.length = m.length + t'.length := by
            have := congrArg List.length hw1
            simp only [List.length_append, List.length_cons] at this; omega
          have e : (m.length + (t'.length + 1)) * (ps.length + 1) =
              (m.length + t'.length) * (ps.length + 1) + (ps.length + 1) := by
            rw [show m.length + (t'.length + 1) = (m.length + t'.length) + 1 by omega, Nat.add_mul, Nat.one_mul]
          simp only [List.length_cons] at hn
          rw [e] at hn
          simp only [List.length_nil, Nat.zero_add, Nat.sub_zero, hlw]
          omega)
        have e1 : A ++ (u ++ [x0]) ++ [] ++ w' = A ++ u ++ x0 :: w' := by simp
        rw [e1] at key
        simp only [utf8Len] at key
        rw [hxs]
        show String.splitOnAux _ _ _ _ ⟨0⟩ _ = _
        rw [key]

/-- Lean's `String.splitOn` with a non-empty separator is `spl`. -/
theorem splitOn_spl (xs ps : List Char) (hne : ps ≠ []) :
    String.splitOn (String.ofList xs) (String.ofList ps) = (spl ps [] xs).map String.ofList := by
  have hb : (String.ofList ps == "") = false := by
    cases h : (String.ofList ps == "") with
    | false => rfl
    | true =>
      exfalso
      have := eq_of_beq h
      have h2 := congrArg String.toList this
      simp at h2
      exact hne h2
  unfold String.splitOn
  rw [hb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have := splitAux ps hne ((xs.length + 1) * (ps.length + 1) + ps.length + 1) [] [] [] ps xs [] (by simp) hne
    (by
      have e : (xs.length + 1) * (ps.length + 1) = xs.length * (ps.length + 1) + (ps.length + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      simp only [List.length_nil, Nat.zero_add, Nat.sub_zero]
      omega)
  simpa [utf8Len] using this

end Leanto.Core.Str
