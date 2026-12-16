import Examples.Text

/-! # Proofs: the byte helpers of `Examples/Text.lean` are Lean's UTF-8 -/

namespace Examples.Text

/-- The UTF-8 bytes of a character, as numbers below 256. -/
def utf8Char (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x80 then [n]
  else if n < 0x800 then [0xc0 + n / 0x40, 0x80 + n % 0x40]
  else if n < 0x10000 then [0xe0 + n / 0x1000, 0x80 + n / 0x40 % 0x40, 0x80 + n % 0x40]
  else [0xf0 + n / 0x40000, 0x80 + n / 0x1000 % 0x40, 0x80 + n / 0x40 % 0x40, 0x80 + n % 0x40]

theorem fnvChar_eq (h : UInt32) (c : Char) : fnvChar h c = (utf8Char c).foldl fnvByte h := by
  simp only [fnvChar, utf8Char]; repeat' split
  all_goals rfl

theorem utf8Char_eq (c : Char) : utf8Char c = (String.utf8EncodeChar c).map UInt8.toNat := by
  have hc : c.toNat < 0x110000 := by
    have := c.valid; simp [UInt32.isValidChar, Nat.isValidChar] at this; omega
  have hc : c.val.toNat < 0x110000 := hc
  simp only [utf8Char, String.utf8EncodeChar, Char.toNat]
  generalize c.val.toNat = n at *
  repeat' split
  all_goals first
    | omega
    | (simp only [List.map, UInt8.toNat_ofNat', List.cons.injEq, and_true]; omega)

theorem fnv1a_eq (s : String) :
    fnv1a s = s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt32) * 16777619) 2166136261 := by
  have h1 : ∀ (b : ByteArray) (f : UInt32 → UInt8 → UInt32) i, b.foldl f i = b.data.toList.foldl f i := by
    intro b f i
    have loop : ∀ n j a, j + n = b.size →
        ByteArray.foldlM.loop (m := Id) (fun x y => pure (f x y)) b b.size (Nat.le_refl _) n j a = (b.data.toList.drop j).foldl f a := by
      intro n
      induction n with
      | zero =>
        intro j a h
        rw [ByteArray.foldlM.loop, dif_neg (by omega), List.drop_of_length_le (by simp; show b.size ≤ j; omega)]; rfl
      | succ n ih =>
        intro j a h
        have hj : j < b.data.toList.length := by simp; show j < b.size; omega
        rw [ByteArray.foldlM.loop, dif_pos (by omega), List.drop_eq_getElem_cons hj, List.foldl_cons, ← ih (j + 1) _ (by omega)]
        rfl
    show ByteArray.foldlM (m := Id) (fun x y => pure (f x y)) i b = _
    rw [ByteArray.foldlM, dif_pos (Nat.le_refl _)]
    exact loop b.size 0 i (by omega)
  have h2 : s.toUTF8.data.toList = s.toList.flatMap String.utf8EncodeChar := by
    have : s.toUTF8 = s.toList.utf8Encode := by
      conv => lhs; rw [← String.ofList_toList (s := s)]
      rfl
    rw [this, List.utf8Encode]; simp
  rw [h1, h2, fnv1a]
  have hb : ∀ b : UInt8, UInt32.ofNat b.toNat = b.toUInt32 := fun b => UInt32.toNat_inj.mp (by simp)
  generalize (2166136261 : UInt32) = i
  induction s.toList generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append, ih, fnvChar_eq, utf8Char_eq, List.foldl_map, fnvByte, hb]

end Examples.Text
