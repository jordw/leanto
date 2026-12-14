import Correctness.Runtime.RustStd

namespace Correctness.Runtime.RustStr

theorem enc_lt (c : Char) : ∀ b ∈ String.utf8EncodeChar c, b.toNat < 0xF8 := by
  intro b hb
  have e1 : ∀ x : UInt8, (x &&& 0x1f ||| 0xc0).toNat < 0xF8 := by decide
  have e2 : ∀ x : UInt8, (x &&& 0x0f ||| 0xe0).toNat < 0xF8 := by decide
  have e3 : ∀ x : UInt8, (x &&& 0x07 ||| 0xf0).toNat < 0xF8 := by decide
  have e4 : ∀ x : UInt8, (x &&& 0x3f ||| 0x80).toNat < 0xF8 := by decide
  by_cases h1 : c.utf8Size = 1
  · rw [String.utf8EncodeChar_eq_singleton h1] at hb
    simp only [List.mem_singleton] at hb; subst hb
    have : c.val ≤ 0x7f := Char.utf8Size_eq_one_iff.1 h1
    have : c.val.toNat ≤ 0x7f := by simpa [UInt32.le_iff_toNat_le] using this
    rw [UInt32.toNat_toUInt8]; omega
  by_cases h2 : c.utf8Size = 2
  · rw [String.utf8EncodeChar_eq_cons_cons h2] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact e1 _
    · exact e4 _
  by_cases h3 : c.utf8Size = 3
  · rw [String.utf8EncodeChar_eq_cons_cons_cons h3] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact e2 _
    · exact e4 _
    · exact e4 _
  have h4 : c.utf8Size = 4 := by
    have := Char.utf8Size_le_four c
    have := Char.utf8Size_pos c
    omega
  rw [String.utf8EncodeChar_eq_cons_cons_cons_cons h4] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact e3 _
  · exact e4 _
  · exact e4 _
  · exact e4 _


theorem byte_lt (s : String) (i : Nat) (h : i < s.toByteArray.size) : s.toByteArray[i].toNat < 0xF8 := by
  have e : s.toByteArray = s.toList.utf8Encode := by
    have := String.toByteArray_ofList (l := s.toList)
    rwa [String.ofList_toList] at this
  have hm : ∀ (B : ByteArray), B = s.toList.utf8Encode → ∀ (h : i < B.size), B[i] ∈ s.toList.flatMap String.utf8EncodeChar := by
    intro B hB h
    subst hB
    have : (s.toList.utf8Encode)[i] = (s.toList.flatMap String.utf8EncodeChar)[i]'(by simpa [List.utf8Encode, ByteArray.size] using h) := by
      simp [List.utf8Encode, ByteArray.getElem_eq_getElem_data]
    rw [this]
    exact List.getElem_mem _
  have := hm _ e h
  rw [List.mem_flatMap] at this
  obtain ⟨c, _, hc⟩ := this
  exact enc_lt c _ hc


theorem fb_iff (b : UInt8) (hb : b.toNat < 0xF8) : (b.toInt8.toInt ≥ -64) ↔ b.IsUTF8FirstByte := by
  revert hb
  unfold UInt8.IsUTF8FirstByte
  revert b
  decide

-- model: Rust `str::is_char_boundary` (core/str/mod.rs): index 0 is a boundary, an index at or past the end is one only if it is the end, else the byte there is not a UTF-8 continuation byte, `(b as i8) >= -0x40`.
def hIsCharBoundary (s : String) (i : Nat) : Bool :=
  if i = 0 then true
  else if h : i < s.utf8ByteSize then decide ((s.toByteArray[i]'(by simpa using h)).toInt8.toInt ≥ -64)
  else decide (i = s.utf8ByteSize)

theorem ibc (s : String) (i : Nat) : hIsCharBoundary s i = String.Pos.Raw.isValid s ⟨i⟩ := by
  unfold hIsCharBoundary String.Pos.Raw.isValid
  by_cases h0 : i = 0
  · subst h0
    by_cases h : (0 : Nat) < s.utf8ByteSize
    · have h' : (⟨0⟩ : String.Pos.Raw) < s.rawEndPos := by simpa [String.Pos.Raw.lt_iff] using h
      simp only [if_true, h', dite_true]
      have := String.isUTF8FirstByte_getUTF8Byte_zero (b := s) (h := h')
      simp [this]
    · have : (⟨0⟩ : String.Pos.Raw) = s.rawEndPos := by
        ext; simp; omega
      simp [this, String.Pos.Raw.lt_iff]
  · by_cases h : i < s.utf8ByteSize
    · have h' : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos := by simpa [String.Pos.Raw.lt_iff] using h
      simp only [h0, ite_false, h, h', dite_true]
      have hb := byte_lt s i (by simpa using h)
      have := fb_iff _ hb
      simp only [String.getUTF8Byte_eq_getElem]
      exact decide_eq_decide.2 this
    · have h' : ¬ (⟨i⟩ : String.Pos.Raw) < s.rawEndPos := by simpa [String.Pos.Raw.lt_iff] using h
      simp only [h0, ite_false, h, h', dite_false]
      simp [String.Pos.Raw.ext_iff]

end Correctness.Runtime.RustStr
