import Correctness.Runtime.RustStd
import Leanto.IR.EvalPrim

namespace Correctness.Runtime.RustStr
open HostRust Correctness.Runtime.Rust Correctness.Runtime.RustStd Leanto.IR Leanto.IR.Eval

theorem size_list (cs : List Char) : (String.ofList cs).utf8ByteSize = (cs.map Char.utf8Size).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have : c :: cs = [c] ++ cs := rfl
    rw [this, String.ofList_append]
    simp [ih]

theorem size_str (s : String) : s.utf8ByteSize = (s.toList.map Char.utf8Size).sum := by
  have := size_list s.toList
  simpa using this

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


/-! ## Boundaries, slices and scans at the character level -/

/-- The UTF-8 length of a character list. -/
def sz (cs : List Char) : Nat := (cs.map Char.utf8Size).sum

@[simp] theorem sz_nil : sz [] = 0 := rfl
@[simp] theorem sz_cons (c : Char) (cs : List Char) : sz (c :: cs) = c.utf8Size + sz cs := by
  simp [sz]
theorem sz_append (a b : List Char) : sz (a ++ b) = sz a + sz b := by
  simp [sz, List.sum_append]

/-- `i` is a character boundary of `cs` (an offset of a character start, or the end). -/
def bdy : List Char → Nat → Bool
  | [], i => decide (i = 0)
  | c :: cs, i => decide (i = 0) || (decide (c.utf8Size ≤ i) && bdy cs (i - c.utf8Size))

theorem bdy_iff (cs : List Char) (i : Nat) : bdy cs i = true ↔ ∃ k, i = sz (cs.take k) := by
  induction cs generalizing i with
  | nil => simp [bdy]
  | cons c cs ih =>
    simp only [bdy, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, ih]
    constructor
    · rintro (h | ⟨h1, k, h2⟩)
      · exact ⟨0, by simp [h]⟩
      · exact ⟨k + 1, by simp [sz_cons]; omega⟩
    · rintro ⟨k, h⟩
      cases k with
      | zero => left; simpa using h
      | succ k => right; simp [sz_cons] at h; exact ⟨by omega, k, by omega⟩

theorem bdy_valid (s : String) (i : Nat) : bdy s.toList i = String.Pos.Raw.isValid s ⟨i⟩ := by
  apply Bool.eq_iff_iff.2
  rw [bdy_iff, String.Pos.Raw.isValid_eq_true_iff, String.Pos.Raw.isValid_iff_exists_take_toList]
  simp only [sz, size_list]


-- model: `&s[i..]` for a character boundary `i`: the characters whose bytes start at or after byte `i` (UTF-8 is a concatenation of its characters' encodings; the standard library panics at a non-boundary, which no use here reaches).
def dropB : List Char → Nat → List Char
  | [], _ => []
  | c :: cs, i => if i = 0 then c :: cs else dropB cs (i - c.utf8Size)
-- model: the first `j` bytes of a string, `&s[..j]`, for a character boundary `j`.
def takeB : List Char → Nat → List Char
  | [], _ => []
  | c :: cs, j => if j = 0 then [] else c :: takeB cs (j - c.utf8Size)
-- model: `&s[i..]`, `&s[i..j]` and `&s[..j]` of a string at character boundaries.
def hSliceFrom (s : String) (i : Nat) : String := String.ofList (dropB s.toList i)
def hSlice (s : String) (i j : Nat) : String := String.ofList (takeB (dropB s.toList i) (j - i))
def hSliceTo (s : String) (j : Nat) : String := String.ofList (takeB s.toList j)

/-- `p` as an index if it is below `n`. -/
def below (p : N) (n : Nat) : Option Nat := (p.toUsize).filter (fun i => decide (i < n))

theorem below_spec {p : N} (hp : p.Ok) (n : Nat) (hn : n < 2 ^ 63) :
    (p.val < n → below p n = some p.val) ∧ (n ≤ p.val → below p n = none) := by
  have h := N.toUsize_spec hp
  constructor
  · intro h1
    have := h.1 (by omega)
    simp [below, this, h1]
  · intro h1
    by_cases h2 : p.val < 2 ^ 64
    · have := h.1 h2
      simp [below, this]; omega
    · simp [below, h.2 (by omega)]

theorem dropB_append (pre rest : List Char) : dropB (pre ++ rest) (sz pre) = rest := by
  induction pre with
  | nil => cases rest <;> simp [dropB]
  | cons c pre ih =>
    have := Char.utf8Size_pos c
    simp only [List.cons_append, sz_cons, dropB]
    rw [if_neg (by omega)]
    have e : c.utf8Size + sz pre - c.utf8Size = sz pre := by omega
    rw [e]; exact ih

theorem getAux_lt (cs : List Char) (o p : Nat) (h : p < o) : String.Pos.Raw.utf8GetAux cs ⟨o⟩ ⟨p⟩ = default := by
  induction cs generalizing o with
  | nil => rfl
  | cons c cs ih =>
    have := Char.utf8Size_pos c
    have e2 : (⟨o⟩ : String.Pos.Raw) + c = ⟨o + c.utf8Size⟩ := rfl
    simp only [String.Pos.Raw.utf8GetAux]
    rw [if_neg (by intro h'; injection h' with h'; omega), e2]
    exact ih _ (by omega)

theorem getAux (cs : List Char) (o k : Nat) :
    String.Pos.Raw.utf8GetAux cs ⟨o⟩ ⟨o + k⟩ = if bdy cs k = true ∧ k < sz cs then (dropB cs k).headD 'A' else 'A' := by
  induction cs generalizing o k with
  | nil => simp [String.Pos.Raw.utf8GetAux, bdy]
  | cons c cs ih =>
    have hc := Char.utf8Size_pos c
    have e2 : (⟨o⟩ : String.Pos.Raw) + c = ⟨o + c.utf8Size⟩ := rfl
    simp only [String.Pos.Raw.utf8GetAux]
    by_cases hk : k = 0
    · subst hk; simp [bdy, dropB, sz_cons, Nat.pos_iff_ne_zero.1 hc]
    · rw [if_neg (by intro h'; injection h' with h'; omega)]
      by_cases h2 : c.utf8Size ≤ k
      · have e : (⟨o + k⟩ : String.Pos.Raw) = ⟨(o + c.utf8Size) + (k - c.utf8Size)⟩ := by
          congr 1; omega
        rw [e2, e, ih]
        simp [bdy, dropB, sz_cons, hk, h2]
        have : (k - c.utf8Size < sz cs) ↔ (k < c.utf8Size + sz cs) := by omega
        simp only [this]
      · have := getAux_lt cs (o + c.utf8Size) (o + k) (by omega)
        rw [e2, this]
        simp [bdy, hk, h2]


/-! ## The functions -/

-- model: Rust `str::chars()` (the code points in order), `str::len()` (the number of UTF-8 bytes), `str::bytes()` (the UTF-8 bytes), `String::push` and `String::push_str` (append a `char` / a `&str`).
def hChars (s : String) : List Char := s.toList
def hLen (s : String) : Nat := s.utf8ByteSize
def hBytes (s : String) : List UInt8 := s.toUTF8.toList
def hPush (s : String) (c : Char) : String := s.push c
def hPushStr (s t : String) : String := s ++ t

/-- `Nat::from_usize`. -/
def natOfUsize (n : Nat) : N := .small n

/- source: runtime/rs/rt.rs
pub fn str_length(s: &str) -> Nat {
    Nat::from_usize(s.chars().count())
}
-/
def strLength (s : String) : N := natOfUsize (hChars s).length

theorem len_le (s : String) : s.length ≤ s.utf8ByteSize := by
  rw [size_str, ← String.length_toList]
  generalize s.toList = cs
  induction cs with
  | nil => simp
  | cons c cs ih => simp; have := Char.utf8Size_pos c; omega

theorem strLength_spec (s : String) (h : s.utf8ByteSize < 2 ^ 63) :
    (strLength s).Ok ∧ (strLength s).val = s.length := by
  have h1 := len_le s
  exact ⟨by show s.length < 2 ^ 64; omega, rfl⟩

/- source: runtime/rs/rt.rs
pub fn str_chars(s: &str) -> List<char> {
    s.chars().collect()
}
-/
def strChars (s : String) : List Char := hChars s

theorem strChars_spec (s : String) : strChars s = s.toList := rfl

/- source: runtime/rs/rt.rs
pub fn str_utf8(s: &str) -> List<u8> {
    s.bytes().collect()
}
-/
def strUtf8 (s : String) : List UInt8 := hBytes s

theorem strUtf8_spec (s : String) : strUtf8 s = s.toUTF8.toList := rfl

/- source: runtime/rs/rt.rs
pub fn str_push(mut s: String, c: char) -> String {
    s.push(c);
    s
}
-/
def strPush (s : String) (c : Char) : String := hPush s c

theorem strPush_spec (s : String) (c : Char) : strPush s c = s.push c := rfl

/- source: runtime/rs/rt.rs
pub fn str_utf8_size(s: &str) -> Nat {
    Nat::from_usize(s.len())
}
-/
def strUtf8Size (s : String) : N := natOfUsize (hLen s)

theorem strUtf8Size_spec (s : String) (h : s.utf8ByteSize < 2 ^ 63) :
    (strUtf8Size s).Ok ∧ (strUtf8Size s).val = s.utf8ByteSize :=
  ⟨by show s.utf8ByteSize < 2 ^ 64; omega, rfl⟩

/- source: runtime/rs/rt.rs
pub fn str_is_valid(s: &str, p: &Nat) -> bool {
    match below(p, s.len()) {
        Some(i) => s.is_char_boundary(i),
        None => p.to_usize() == Some(s.len()),
    }
}
-/
def strIsValid (s : String) (p : N) : Bool :=
  match below p (hLen s) with
  | some i => hIsCharBoundary s i
  | none => decide (p.toUsize = some (hLen s))

theorem strIsValid_spec (s : String) (p : N) (hp : p.Ok) (h : s.utf8ByteSize < 2 ^ 63) :
    strIsValid s p = String.Pos.Raw.isValid s ⟨p.val⟩ := by
  have hb := below_spec hp s.utf8ByteSize h
  have hu := N.toUsize_spec hp
  by_cases h1 : p.val < s.utf8ByteSize
  · simp only [strIsValid, hLen, hb.1 h1]
    exact ibc s _
  · simp only [strIsValid, hLen, hb.2 (by omega)]
    have hn : ¬ (⟨p.val⟩ : String.Pos.Raw) < s.rawEndPos := by
      simp only [String.Pos.Raw.lt_iff, String.byteIdx_rawEndPos]; omega
    unfold String.Pos.Raw.isValid
    rw [dif_neg hn]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, String.Pos.Raw.ext_iff, String.byteIdx_rawEndPos]
    by_cases h2 : p.val < 2 ^ 64
    · rw [hu.1 h2]; simp
    · rw [hu.2 (by omega)]; simp; omega

/- source: runtime/rs/rt.rs
pub fn str_get(s: &str, p: &Nat) -> char {
    match below(p, s.len()) {
        Some(i) if s.is_char_boundary(i) => s[i..].chars().next().unwrap_or('A'),
        _ => 'A',
    }
}
-/
def strGet (s : String) (p : N) : Char :=
  match below p (hLen s) with
  | some i => if hIsCharBoundary s i then (hChars (hSliceFrom s i)).head?.getD 'A' else 'A'
  | none => 'A'

theorem strGet_spec (s : String) (p : N) (hp : p.Ok) (h : s.utf8ByteSize < 2 ^ 63) :
    strGet s p = String.Pos.Raw.get s ⟨p.val⟩ := by
  have hb := below_spec hp s.utf8ByteSize h
  have ga := getAux s.toList 0 p.val
  rw [Nat.zero_add] at ga
  have gg : String.Pos.Raw.get s ⟨p.val⟩ = String.Pos.Raw.utf8GetAux s.toList ⟨0⟩ ⟨p.val⟩ := rfl
  rw [gg, ga]
  have hs := size_str s
  by_cases h1 : p.val < s.utf8ByteSize
  · simp only [strGet, hLen, hb.1 h1]
    rw [ibc, ← bdy_valid]
    by_cases h2 : bdy s.toList p.val = true
    · have hlt : p.val < sz s.toList := by simp only [sz]; omega
      simp [h2, hlt, hSliceFrom, hChars, List.headD_eq_head?_getD]
    · simp [h2]
  · simp only [strGet, hLen, hb.2 (by omega)]
    have : ¬ p.val < sz s.toList := by simp only [sz]; omega
    simp [this]


/-! ### `str_prev` -/

/-- The Rust loop `while j > 0 && !s.is_char_boundary(j) { j -= 1; }`, as a recursion on `j`, over any boundary test. -/
def scanDown (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j + 1 => if !b (j + 1) then scanDown b j else j + 1

theorem bdy_zero (cs : List Char) : bdy cs 0 = true := by cases cs <;> simp [bdy]

theorem scanDown_cons_lt (c : Char) (cs : List Char) (j : Nat) (h : j < c.utf8Size) :
    scanDown (bdy (c :: cs)) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have : bdy (c :: cs) (j + 1) = false := by
      simp only [bdy]; simp; omega
    simp [scanDown, this, ih (by omega)]

theorem scanDown_cons_ge (c : Char) (cs : List Char) (j : Nat) (h : c.utf8Size ≤ j) :
    scanDown (bdy (c :: cs)) j = c.utf8Size + scanDown (bdy cs) (j - c.utf8Size) := by
  have hc := Char.utf8Size_pos c
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h1 : c.utf8Size = j + 1
    · have : bdy (c :: cs) (j + 1) = true := by simp [bdy, ← h1, bdy_zero]
      have e0 : j + 1 - c.utf8Size = 0 := by omega
      simp only [scanDown, this, e0]
      simp [← h1]
    · have h2 := ih (by omega)
      have e : j + 1 - c.utf8Size = (j - c.utf8Size) + 1 := by omega
      have hb : bdy (c :: cs) (j + 1) = bdy cs ((j - c.utf8Size) + 1) := by
        simp only [bdy]; simp [h, e]
      rw [e]
      simp only [scanDown, hb, h2]
      split <;> simp_all <;> omega

theorem prevAux (cs : List Char) (o m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ sz cs) :
    String.Pos.Raw.utf8PrevAux cs ⟨o⟩ ⟨o + m⟩ = ⟨o + scanDown (bdy cs) (m - 1)⟩ := by
  induction cs generalizing o m with
  | nil => simp at h2; omega
  | cons c cs ih =>
    have hc := Char.utf8Size_pos c
    have e2 : (⟨o⟩ : String.Pos.Raw) + c = ⟨o + c.utf8Size⟩ := rfl
    simp only [String.Pos.Raw.utf8PrevAux, e2]
    by_cases h3 : m ≤ c.utf8Size
    · rw [if_pos (by simp [String.Pos.Raw.le_iff]; omega), scanDown_cons_lt c cs (m - 1) (by omega)]
      rfl
    · rw [if_neg (by simp [String.Pos.Raw.le_iff]; omega)]
      have e : (⟨o + m⟩ : String.Pos.Raw) = ⟨(o + c.utf8Size) + (m - c.utf8Size)⟩ := by
        congr 1; omega
      rw [e, ih _ _ (by omega) (by simp [sz_cons] at h2; omega), scanDown_cons_ge c cs (m - 1) (by omega)]
      have : m - 1 - c.utf8Size = m - c.utf8Size - 1 := by omega
      rw [this]
      congr 1; omega

theorem prevAux_big (cs : List Char) (o m : Nat) (h : sz cs < m) :
    String.Pos.Raw.utf8PrevAux cs ⟨o⟩ ⟨o + m⟩ = ⟨o + m - 1⟩ := by
  induction cs generalizing o m with
  | nil => rfl
  | cons c cs ih =>
    have hc := Char.utf8Size_pos c
    have e2 : (⟨o⟩ : String.Pos.Raw) + c = ⟨o + c.utf8Size⟩ := rfl
    simp only [sz_cons] at h
    simp only [String.Pos.Raw.utf8PrevAux, e2]
    rw [if_neg (by simp [String.Pos.Raw.le_iff]; omega)]
    have e : (⟨o + m⟩ : String.Pos.Raw) = ⟨(o + c.utf8Size) + (m - c.utf8Size)⟩ := by
      congr 1; omega
    rw [e, ih _ _ (by omega)]
    congr 1; omega


theorem scanDown_le (b : Nat → Bool) (j : Nat) : scanDown b j ≤ j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => simp only [scanDown]; split <;> omega

theorem scanDown_ext (b b' : Nat → Bool) (h : ∀ i, b i = b' i) (j : Nat) : scanDown b j = scanDown b' j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [scanDown, h, ih]

/- source: runtime/rs/rt.rs
pub fn str_prev(s: &str, p: &Nat) -> Nat {
    match p.to_usize() {
        Some(0) => Nat::from_usize(0),
        Some(i) if i <= s.len() => {
            let mut j = i - 1;
            while j > 0 && !s.is_char_boundary(j) {
                j -= 1;
            }
            Nat::from_usize(j)
        }
        _ => p.clone() - Nat::from_usize(1),
    }
}
-/
def strPrev (s : String) (p : N) : N :=
  match p.toUsize with
  | some 0 => natOfUsize 0
  | some i =>
    if i ≤ hLen s then natOfUsize (scanDown (hIsCharBoundary s) (i - 1))
    else natSub p (natOfUsize 1)
  | none => natSub p (natOfUsize 1)

theorem strPrev_spec (s : String) (p : N) (hp : p.Ok) (h : s.utf8ByteSize < 2 ^ 63) :
    (strPrev s p).Ok ∧ (strPrev s p).val = (String.Pos.Raw.prev s ⟨p.val⟩).byteIdx := by
  have hu := N.toUsize_spec hp
  have hpv : String.Pos.Raw.prev s ⟨p.val⟩ = String.Pos.Raw.utf8PrevAux s.toList ⟨0⟩ ⟨p.val⟩ := rfl
  have hsz : sz s.toList = s.utf8ByteSize := (size_str s).symm
  have hok1 : (natOfUsize 1).Ok ∧ (natOfUsize 1).val = 1 := ⟨by show 1 < 2 ^ 64; omega, rfl⟩
  have big : s.utf8ByteSize < p.val → (natSub p (natOfUsize 1)).Ok ∧
      (natSub p (natOfUsize 1)).val = (String.Pos.Raw.prev s ⟨p.val⟩).byteIdx := by
    intro hlt
    have := natSub_spec hp hok1.1
    rw [hok1.2] at this
    have e := prevAux_big s.toList 0 p.val (by omega)
    rw [Nat.zero_add] at e
    rw [hpv, e]
    exact ⟨this.1, by rw [this.2]⟩
  by_cases h0 : p.val = 0
  · have h2 : p.val < 2 ^ 64 := by have : p.val = 0 := h0; omega
    have : strPrev s p = natOfUsize 0 := by
      simp only [strPrev, hu.1 h2, h0]
    rw [this]
    have e : (⟨p.val⟩ : String.Pos.Raw) = 0 := by ext; simp [h0]
    rw [e, String.Pos.Raw.prev_zero]
    exact ⟨by show 0 < 2 ^ 64; omega, rfl⟩
  · by_cases hle : p.val ≤ s.utf8ByteSize
    · have h2 : p.val < 2 ^ 64 := by omega
      obtain ⟨k, hk⟩ : ∃ k, p.val = k + 1 := ⟨p.val - 1, by omega⟩
      have : strPrev s p = natOfUsize (scanDown (hIsCharBoundary s) k) := by
        have hh := hu.1 h2
        rw [hk] at hh
        simp only [strPrev, hh]
        rw [if_pos (show k + 1 ≤ hLen s by unfold hLen; omega)]
        simp
      rw [this, hpv]
      have e := prevAux s.toList 0 p.val (by omega) (by omega)
      rw [Nat.zero_add] at e
      rw [e]
      have : scanDown (hIsCharBoundary s) k = scanDown (bdy s.toList) k :=
        scanDown_ext _ _ (fun i => by rw [ibc, bdy_valid]) k
      refine ⟨by have := scanDown_le (hIsCharBoundary s) k; show _ < 2 ^ 64; omega, ?_⟩
      show scanDown (hIsCharBoundary s) k = _
      rw [this]; simp [hk]
    · have hlt : s.utf8ByteSize < p.val := by omega
      have e : strPrev s p = natSub p (natOfUsize 1) := by
        by_cases h2 : p.val < 2 ^ 64
        · have hh := hu.1 h2
          obtain ⟨k, hk⟩ : ∃ k, p.val = k + 1 := ⟨p.val - 1, by omega⟩
          rw [hk] at hh
          simp only [strPrev, hh]
          rw [if_neg (show ¬ k + 1 ≤ hLen s by unfold hLen; omega)]
        · simp only [strPrev, hu.2 (by omega)]
      rw [e]; exact big hlt


/-! ### `str_extract` -/

theorem takeB_sz (xs : List Char) : takeB xs (sz xs) = xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have := Char.utf8Size_pos c
    simp only [takeB, sz_cons]
    rw [if_neg (by omega)]
    have e : c.utf8Size + sz cs - c.utf8Size = sz cs := by omega
    rw [e, ih]

theorem bdy_dropB (cs : List Char) (k : Nat) (h : bdy cs k = true) (j : Nat) :
    bdy (dropB cs k) j = bdy cs (k + j) := by
  induction cs generalizing k with
  | nil => simp [bdy] at h; subst h; simp [dropB]
  | cons c cs ih =>
    by_cases hk : k = 0
    · subst hk; simp [dropB]
    · have hc := Char.utf8Size_pos c
      simp only [bdy, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
      rcases h with h | ⟨h1, h2⟩
      · exact absurd h hk
      · simp only [dropB, hk, ite_false]
        rw [ih _ h2]
        simp only [bdy]
        have e : k + j - c.utf8Size = k - c.utf8Size + j := by omega
        rw [e]
        have : decide (c.utf8Size ≤ k + j) = true := by simp; omega
        simp [this]
        intro h; omega

theorem sz_dropB (cs : List Char) (k : Nat) (h : bdy cs k = true) (hk : k ≤ sz cs) :
    sz (dropB cs k) = sz cs - k := by
  induction cs generalizing k with
  | nil => simp [bdy] at h; subst h; simp [dropB]
  | cons c cs ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [dropB]
    · have hc := Char.utf8Size_pos c
      simp only [bdy, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
      rcases h with h | ⟨h1, h2⟩
      · exact absurd h hk0
      · simp only [dropB, hk0, ite_false]
        simp only [sz_cons] at hk ⊢
        rw [ih _ h2 (by omega)]
        omega

theorem go2_lt (cs : List Char) (o p : Nat) (h : p < o) :
    String.Pos.Raw.extract.go₂ cs ⟨o⟩ ⟨p⟩ = cs := by
  induction cs generalizing o with
  | nil => rfl
  | cons c cs ih =>
    have := Char.utf8Size_pos c
    have e2 : (⟨o⟩ : String.Pos.Raw) + c = ⟨o + c.utf8Size⟩ := rfl
    simp only [String.Pos.Raw.extract.go₂, e2]
    rw [if_neg (by intro h'; injection h' with h'; omega), ih _ (by omega)]

theorem go2 (cs : List Char) (o m : Nat) :
    String.Pos.Raw.extract.go₂ cs ⟨o⟩ ⟨o + m⟩ = if bdy cs m = true ∧ m ≤ sz cs then takeB cs m else cs := by
  induction cs generalizing o m with
  | nil => simp [String.Pos.Raw.extract.go₂, bdy, takeB]
  | cons c cs ih =>
    have hc := Char.utf8Size_pos c
    have e2 : (⟨o⟩ : String.Pos.Raw) + c = ⟨o + c.utf8Size⟩ := rfl
    simp only [String.Pos.Raw.extract.go₂, e2]
    by_cases hm : m = 0
    · subst hm; simp [takeB, bdy]
    · rw [if_neg (by intro h'; injection h' with h'; omega)]
      by_cases h2 : c.utf8Size ≤ m
      · have e : (⟨o + m⟩ : String.Pos.Raw) = ⟨(o + c.utf8Size) + (m - c.utf8Size)⟩ := by
          congr 1; omega
        rw [e, ih]
        simp only [bdy, takeB, sz_cons, hm, ite_false]
        have : (m - c.utf8Size ≤ sz cs) ↔ (m ≤ c.utf8Size + sz cs) := by omega
        simp [h2, this]
        split <;> simp
      · have := go2_lt cs (o + c.utf8Size) (o + m) (by omega)
        rw [this]
        have hb : bdy (c :: cs) m = false := by
          simp only [bdy]; simp [hm]; omega
        simp [hb]


theorem go1_lt (cs : List Char) (o b e : Nat) (h : b < o) :
    String.Pos.Raw.extract.go₁ cs ⟨o⟩ ⟨b⟩ ⟨e⟩ = [] := by
  induction cs generalizing o with
  | nil => rfl
  | cons c cs ih =>
    have := Char.utf8Size_pos c
    have e2 : (⟨o⟩ : String.Pos.Raw) + c = ⟨o + c.utf8Size⟩ := rfl
    simp only [String.Pos.Raw.extract.go₁, e2]
    rw [if_neg (by intro h'; injection h' with h'; omega), ih _ (by omega)]

theorem go1 (cs : List Char) (o k m : Nat) (hkm : k < m) :
    String.Pos.Raw.extract.go₁ cs ⟨o⟩ ⟨o + k⟩ ⟨o + m⟩ =
      if bdy cs k = true ∧ k < sz cs then String.Pos.Raw.extract.go₂ (dropB cs k) ⟨o + k⟩ ⟨o + m⟩ else [] := by
  induction cs generalizing o k m with
  | nil => simp [String.Pos.Raw.extract.go₁, bdy]
  | cons c cs ih =>
    have hc := Char.utf8Size_pos c
    have e2 : (⟨o⟩ : String.Pos.Raw) + c = ⟨o + c.utf8Size⟩ := rfl
    simp only [String.Pos.Raw.extract.go₁]
    by_cases hk : k = 0
    · subst hk; simp [bdy, dropB, sz_cons, Nat.pos_iff_ne_zero.1 hc]
    · rw [if_neg (by intro h'; injection h' with h'; omega)]
      by_cases h2 : c.utf8Size ≤ k
      · have ek : (⟨o + k⟩ : String.Pos.Raw) = ⟨(o + c.utf8Size) + (k - c.utf8Size)⟩ := by
          congr 1; omega
        have em : (⟨o + m⟩ : String.Pos.Raw) = ⟨(o + c.utf8Size) + (m - c.utf8Size)⟩ := by
          congr 1; omega
        rw [e2, ek, em, ih _ _ _ (by omega)]
        simp only [bdy, dropB, sz_cons, hk, ite_false]
        have hl : (k - c.utf8Size < sz cs) ↔ (k < c.utf8Size + sz cs) := by omega
        simp [hk, h2, hl]
      · have := go1_lt cs (o + c.utf8Size) (o + k) (o + m) (by omega)
        rw [e2, this]
        have hb : bdy (c :: cs) k = false := by
          simp only [bdy]; simp [hk]; omega
        simp [hb]


theorem hib (s : String) (i : Nat) : hIsCharBoundary s i = bdy s.toList i := by
  rw [ibc, bdy_valid]

/- source: runtime/rs/rt.rs
pub fn str_extract(s: &str, b: &Nat, e: &Nat) -> String {
    match below(b, s.len()) {
        Some(i) if b < e && s.is_char_boundary(i) => {
            let end = below(e, s.len()).filter(|&j| s.is_char_boundary(j)).unwrap_or(s.len());
            s[i..end].to_string()
        }
        _ => String::new(),
    }
}
-/
def strExtract (s : String) (b e : N) : String :=
  match below b (hLen s) with
  | some i =>
    if natCmp b e = .lt ∧ hIsCharBoundary s i = true then
      let end_ := ((below e (hLen s)).filter (fun j => hIsCharBoundary s j)).getD (hLen s)
      hSlice s i end_
    else ""
  | none => ""

theorem bdy_sz (cs : List Char) : bdy cs (sz cs) = true := by
  induction cs with
  | nil => simp [bdy]
  | cons c cs ih =>
    have := Char.utf8Size_pos c
    simp only [bdy, sz_cons]
    have e : c.utf8Size + sz cs - c.utf8Size = sz cs := by omega
    simp [e, ih]

theorem strExtract_spec (s : String) (b e : N) (hb : b.Ok) (he : e.Ok) (h : s.utf8ByteSize < 2 ^ 63) :
    strExtract s b e = String.Pos.Raw.extract s ⟨b.val⟩ ⟨e.val⟩ := by
  have hbb := below_spec hb s.utf8ByteSize h
  have heb := below_spec he s.utf8ByteSize h
  have hc := natCmp_spec hb he
  have hsz : sz s.toList = s.utf8ByteSize := (size_str s).symm
  have hlen : hLen s = s.utf8ByteSize := rfl
  show _ = (if (⟨b.val⟩ : String.Pos.Raw).byteIdx ≥ (⟨e.val⟩ : String.Pos.Raw).byteIdx then "" else
    String.ofList (String.Pos.Raw.extract.go₁ s.toList ⟨0⟩ ⟨b.val⟩ ⟨e.val⟩))
  by_cases h1 : b.val < s.utf8ByteSize
  · simp only [strExtract, hlen, hbb.1 h1]
    by_cases h2 : b.val < e.val
    · have hlt : natCmp b e = .lt := by rw [hc]; exact Nat.compare_eq_lt.2 h2
      simp only [hlt, true_and, hib]
      have h3 : ¬ (b.val ≥ e.val) := by omega
      simp only [h3, ite_false]
      have g1 := go1 s.toList 0 b.val e.val h2
      simp only [Nat.zero_add] at g1
      rw [g1]
      by_cases h4 : bdy s.toList b.val = true
      · have h5 : b.val < sz s.toList := by omega
        simp only [h4, h5, and_self, if_true]
        have e1 : (⟨e.val⟩ : String.Pos.Raw) = ⟨b.val + (e.val - b.val)⟩ := by congr 1; omega
        rw [e1]
        have g2 := go2 (dropB s.toList b.val) b.val (e.val - b.val)
        rw [g2, bdy_dropB _ _ h4, sz_dropB _ _ h4 (by omega)]
        have e2 : b.val + (e.val - b.val) = e.val := by omega
        rw [e2]
        simp only [hSlice]
        have hX : takeB (dropB s.toList b.val) (s.utf8ByteSize - b.val) = dropB s.toList b.val := by
          have := takeB_sz (dropB s.toList b.val)
          rwa [sz_dropB _ _ h4 (by omega), hsz] at this
        by_cases h6 : e.val < s.utf8ByteSize
        · rw [heb.1 h6]
          by_cases h7 : bdy s.toList e.val = true
          · have : e.val - b.val ≤ sz s.toList - b.val := by omega
            simp [Option.filter_some, h7, this]
          · simp [Option.filter_some, h7, hX]
        · rw [heb.2 (by omega)]
          simp only [Option.filter_none, Option.getD_none]
          by_cases h7 : bdy s.toList e.val = true ∧ e.val - b.val ≤ sz s.toList - b.val
          · have : e.val = s.utf8ByteSize := by omega
            rw [if_pos h7, hX, this, hX]
          · rw [if_neg h7, hX]
      · simp [h4]
    · have h3 : b.val ≥ e.val := by omega
      have : ¬ natCmp b e = .lt := by rw [hc]; intro h'; have := Nat.compare_eq_lt.1 h'; omega
      simp [this, h3]
  · simp only [strExtract, hlen, hbb.2 (by omega)]
    by_cases h2 : b.val ≥ e.val
    · simp [h2]
    · have h2' : b.val < e.val := by omega
      have g1 := go1 s.toList 0 b.val e.val h2'
      simp only [Nat.zero_add] at g1
      rw [if_neg h2, g1]
      have : ¬ (bdy s.toList b.val = true ∧ b.val < sz s.toList) := by
        intro h'; omega
      simp [this]


/-! ### `str_intercalate` -/

/-- The `for (i, x) in xs.iter().enumerate()` loop of `str_intercalate`, as a recursion over the remaining items. -/
def icLoop (sep : String) : String → Nat → List String → String
  | out, _, [] => out
  | out, i, x :: xs => icLoop sep (hPushStr (if i > 0 then hPushStr out sep else out) x) (i + 1) xs

/- source: runtime/rs/rt.rs
pub fn str_intercalate(sep: &str, xs: &List<String>) -> String {
    let mut out = String::new();
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            out.push_str(sep);
        }
        out.push_str(x);
    }
    out
}
-/
def strIntercalate (sep : String) (xs : List String) : String := icLoop sep "" 0 xs

/-- The separator-prefixed tail of an intercalation. -/
def icJ (sep : String) (xs : List String) : String := xs.foldr (fun x r => sep ++ x ++ r) ""

theorem icLoop_tail (sep : String) (xs : List String) : ∀ (out : String) (i : Nat), 0 < i →
    icLoop sep out i xs = out ++ icJ sep xs := by
  induction xs with
  | nil => intro out i _; simp [icLoop, icJ]
  | cons x xs ih =>
    intro out i hi
    simp only [icLoop, hPushStr, if_pos hi]
    rw [ih _ _ (by omega)]
    simp [icJ, String.append_assoc]

theorem intercalate_J (sep x : String) (xs : List String) :
    String.intercalate sep (x :: xs) = x ++ icJ sep xs := by
  induction xs generalizing x with
  | nil => simp [icJ]
  | cons y ys ih =>
    rw [String.intercalate_cons_cons, ih]
    simp [icJ, String.append_assoc]

theorem strIntercalate_spec (sep : String) (xs : List String) :
    strIntercalate sep xs = String.intercalate sep xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [strIntercalate, icLoop]
    rw [icLoop_tail _ _ _ _ (by omega), intercalate_J]
    simp [hPushStr]


/-! ### Searches -/

/-- `hit` at a boundary depends only on the characters from there on. -/
def scanF (hloc : List Char → Bool) : List Char → Nat → Option Nat
  | [], o => if hloc [] then some o else none
  | c :: cs, o => if hloc (c :: cs) then some o else scanF hloc cs (o + c.utf8Size)

theorem get_split (s : String) (pre c : List Char) (cs : List Char) (h : s.toList = pre ++ c ++ cs) : True := trivial

theorem get_at (s : String) (pre rest : List Char) (h : s.toList = pre ++ rest) (hne : rest ≠ []) :
    String.Pos.Raw.get s ⟨sz pre⟩ = rest.head hne := by
  have ga := getAux s.toList 0 (sz pre)
  rw [Nat.zero_add] at ga
  have gg : String.Pos.Raw.get s ⟨sz pre⟩ = String.Pos.Raw.utf8GetAux s.toList ⟨0⟩ ⟨sz pre⟩ := rfl
  rw [gg, ga]
  have hb : bdy s.toList (sz pre) = true := by
    rw [bdy_iff]; refine ⟨pre.length, ?_⟩; rw [h, List.take_left']; rfl
  have hd : dropB s.toList (sz pre) = rest := by rw [h]; exact dropB_append pre rest
  have hlt : sz pre < sz s.toList := by
    rw [h, sz_append]; cases rest with
    | nil => exact absurd rfl hne
    | cons c cs => have := Char.utf8Size_pos c; simp [sz_cons]; omega
  simp only [hb, hlt, and_self, if_true, hd]
  cases rest with
  | nil => exact absurd rfl hne
  | cons c cs => rfl

theorem searchFwdGo_scan (s : String) (hp : Nat → Bool) (hloc : List Char → Bool)
    (hh : ∀ pre rest, s.toList = pre ++ rest → hp (sz pre) = hloc rest) :
    ∀ (rest pre : List Char), s.toList = pre ++ rest →
      searchFwdGo s (fun x => (pure (hp x) : EvalM Bool)) (sz pre) = (pure (scanF hloc rest (sz pre)) : EvalM (Option Nat)) := by
  intro rest
  induction rest with
  | nil =>
    intro pre h
    rw [searchFwdGo]
    have hs : sz pre = s.utf8ByteSize := by
      rw [size_str, h]; simp [sz, List.map_append]
    rw [hh pre [] h]
    by_cases h1 : hloc [] = true
    · simp [scanF, h1]
    · simp only [Bool.not_eq_true] at h1
      simp [scanF, h1, hs]
  | cons c cs ih =>
    intro pre h
    rw [searchFwdGo]
    have hc := Char.utf8Size_pos c
    rw [hh pre (c :: cs) h]
    by_cases h1 : hloc (c :: cs) = true
    · simp [scanF, h1]
    · simp only [Bool.not_eq_true] at h1
      have hs : ¬ sz pre ≥ s.utf8ByteSize := by
        rw [size_str, h]; simp [sz, List.map_append, sz_cons]; omega
      have hg := get_at s pre (c :: cs) h (by simp)
      have hn : (String.Pos.Raw.next s (posOf (sz pre))).byteIdx = sz (pre ++ [c]) := by
        have : String.Pos.Raw.next s (posOf (sz pre)) = (⟨sz pre⟩ : String.Pos.Raw) + String.Pos.Raw.get s ⟨sz pre⟩ := rfl
        rw [this, hg]
        show sz pre + c.utf8Size = _
        simp [sz_append]
      have hh2 : s.toList = (pre ++ [c]) ++ cs := by rw [h]; simp
      have ih' := ih (pre ++ [c]) hh2
      have hs' : ¬ (sz pre ≥ s.utf8ByteSize) := hs
      simp only [h1, hs', hn]
      have hsc : sz (pre ++ [c]) = sz pre + c.utf8Size := by simp [sz_append]
      rw [hsc] at ih'
      simp [scanF, h1]
      rw [hsc]
      exact ih'


-- model: Rust `str::char_indices()`: the pairs of the byte offset of each character (from `o`) and the character.
def charIdx : List Char → Nat → List (Nat × Char)
  | [], _ => []
  | c :: cs, o => (o, c) :: charIdx cs (o + c.utf8Size)

theorem charIdx_shift (cs : List Char) (d : Nat) :
    charIdx cs d = (charIdx cs 0).map (fun x => (d + x.1, x.2)) := by
  induction cs generalizing d with
  | nil => rfl
  | cons c cs ih =>
    simp only [charIdx, List.map_cons, Nat.add_zero, Nat.zero_add]
    rw [ih (d + c.utf8Size), ih c.utf8Size]
    simp [List.map_map, Function.comp_def, Nat.add_assoc]

def hlocC (p : Char → Bool) : List Char → Bool
  | [] => false
  | c :: _ => p c

theorem scanF_char (p : Char → Bool) (cs : List Char) (d : Nat) :
    scanF (hlocC p) cs d = ((charIdx cs d).find? (fun x => p x.2)).map Prod.fst := by
  induction cs generalizing d with
  | nil => simp [scanF, hlocC, charIdx]
  | cons c cs ih =>
    simp only [scanF, hlocC, charIdx]
    by_cases h : p c = true
    · simp [h, List.find?_cons]
    · simp only [Bool.not_eq_true] at h
      simp [h, List.find?_cons, ih]

theorem find_shift (p : Char → Bool) (cs : List Char) (i : Nat) :
    ((charIdx cs 0).find? (fun x => p x.2)).map (fun x => i + x.1) = scanF (hlocC p) cs i := by
  rw [scanF_char, charIdx_shift cs i, List.find?_map]
  simp [Option.map_map, Function.comp_def]


/- source: runtime/rs/rt.rs
fn valid_pos(s: &str, p: &Nat) -> Option<usize> {
    p.to_usize().filter(|&i| i <= s.len() && s.is_char_boundary(i))
}
-/
def validPos (s : String) (p : N) : Option Nat :=
  (p.toUsize).filter (fun i => decide (i ≤ hLen s) && hIsCharBoundary s i)

theorem validPos_spec (s : String) (p : N) (hp : p.Ok) (h : String.Pos.Raw.isValid s ⟨p.val⟩ = true)
    (hs : s.utf8ByteSize < 2 ^ 63) : validPos s p = some p.val := by
  have hle : p.val ≤ s.utf8ByteSize := by
    refine Decidable.byContradiction fun hc => ?_
    unfold String.Pos.Raw.isValid at h
    rw [dif_neg (by simp only [String.Pos.Raw.lt_iff, String.byteIdx_rawEndPos]; omega)] at h
    simp [String.Pos.Raw.ext_iff] at h
    omega
  have hu := N.toUsize_spec hp
  have h2 : p.val < 2 ^ 64 := by omega
  have hb : hIsCharBoundary s p.val = true := by rw [ibc]; exact h
  simp only [validPos, hu.1 h2, Option.filter_some, hLen, hb]
  simp [hle]


/-- At a valid position, the string is the characters before and after it. -/
theorem split_at (s : String) (i : Nat) (h : String.Pos.Raw.isValid s ⟨i⟩ = true) :
    ∃ pre rest, s.toList = pre ++ rest ∧ sz pre = i ∧ dropB s.toList i = rest := by
  have hb : bdy s.toList i = true := by rw [bdy_valid]; exact h
  obtain ⟨k, hk⟩ := (bdy_iff _ _).1 hb
  refine ⟨s.toList.take k, s.toList.drop k, (List.take_append_drop k _).symm, hk.symm, ?_⟩
  rw [hk]
  have := dropB_append (s.toList.take k) (s.toList.drop k)
  rwa [List.take_append_drop] at this

/- source: runtime/rs/rt.rs
pub fn str_find(s: &str, p: &dyn Fn(char) -> bool, q: &Nat) -> Option<Nat> {
    let i = valid_pos(s, q)?;
    s[i..].char_indices().find(|&(_, c)| p(c)).map(|(j, _)| Nat::from_usize(i + j))
}
-/
def strFind (s : String) (p : Char → Bool) (q : N) : Option N :=
  match validPos s q with
  | none => none
  | some i => ((charIdx (hSliceFrom s i).toList 0).find? (fun x => p x.2)).map (fun x => natOfUsize (i + x.1))

theorem scanF_le (hloc : List Char → Bool) (cs : List Char) (o x : Nat) (h : scanF hloc cs o = some x) :
    x ≤ o + sz cs := by
  induction cs generalizing o with
  | nil => simp [scanF] at h; simp [sz]; omega
  | cons c cs ih =>
    simp only [scanF] at h
    split at h
    · simp at h; subst h; simp [sz_cons]
    · have := ih _ h; simp [sz_cons]; omega

theorem strFind_spec (s : String) (pr : Char → Bool) (q : N) (hq : q.Ok)
    (hv : String.Pos.Raw.isValid s ⟨q.val⟩ = true) (hs : s.utf8ByteSize < 2 ^ 63)
    (hit : Nat → EvalM Bool)
    (hh : ∀ x, hit x = pure (if x ≥ s.utf8ByteSize then false else pr (String.Pos.Raw.get s ⟨x⟩))) :
    searchFwd s q.val hit = (pure ((strFind s pr q).map N.val) : EvalM (Option Nat)) ∧
    ∀ r, strFind s pr q = some r → r.Ok := by
  obtain ⟨pre, rest, hsplit, hsz, hd⟩ := split_at s q.val hv
  have hvp := validPos_spec s q hq hv hs
  have hfun : hit = fun x => (pure (if x ≥ s.utf8ByteSize then false else pr (String.Pos.Raw.get s ⟨x⟩)) : EvalM Bool) :=
    funext hh
  have key := searchFwdGo_scan s (fun x => if x ≥ s.utf8ByteSize then false else pr (String.Pos.Raw.get s ⟨x⟩))
    (hlocC pr) (by
      intro pre' rest' h'
      cases rest' with
      | nil =>
        have : sz pre' = s.utf8ByteSize := by rw [size_str, h']; simp [sz, List.map_append]
        simp [this, hlocC]
      | cons c cs =>
        have hlt : ¬ sz pre' ≥ s.utf8ByteSize := by
          rw [size_str, h']; simp only [sz, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          have := Char.utf8Size_pos c; omega
        have := get_at s pre' (c :: cs) h' (by simp)
        simp [hlt, this, hlocC]) rest pre hsplit
  have key' : searchFwdGo s (fun x => (pure (if x ≥ s.utf8ByteSize then false else pr (String.Pos.Raw.get s ⟨x⟩)) : EvalM Bool)) q.val
      = (pure (scanF (hlocC pr) rest q.val) : EvalM (Option Nat)) := by
    rw [← hsz]; exact key
  have hsr : String.Pos.Raw.isValid s ⟨q.val⟩ = true := hv
  have e1 : searchFwd s q.val hit = searchFwdGo s hit q.val := by
    unfold searchFwd
    simp [posOf, hsr]
  have e2 : strFind s pr q = (scanF (hlocC pr) rest q.val).map natOfUsize := by
    simp only [strFind, hvp, hSliceFrom, String.toList_ofList, hd]
    rw [← hsz, ← find_shift]
    simp [Option.map_map, Function.comp_def]
  constructor
  · rw [e1, hfun, key', e2]
    simp [Option.map_map, Function.comp_def, natOfUsize, N.val]
  · intro r hr
    rw [e2] at hr
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hr
    have := scanF_le _ _ _ _ hx
    have hall : sz s.toList = sz pre + sz rest := by rw [hsplit, sz_append]
    have := (size_str s).symm
    show x < 2 ^ 64
    simp only [sz] at *
    omega


/-! ### `str_rev_find` -/

theorem takeB_append (pre rest : List Char) : takeB (pre ++ rest) (sz pre) = pre := by
  induction pre with
  | nil => cases rest <;> simp [takeB]
  | cons c pre ih =>
    have := Char.utf8Size_pos c
    simp only [List.cons_append, sz_cons, takeB]
    rw [if_neg (by omega)]
    have e : c.utf8Size + sz pre - c.utf8Size = sz pre := by omega
    rw [e, ih]

theorem charIdx_snoc (l : List Char) (c : Char) (o : Nat) :
    charIdx (l ++ [c]) o = charIdx l o ++ [(o + sz l, c)] := by
  induction l generalizing o with
  | nil => simp [charIdx]
  | cons d l ih =>
    simp only [List.cons_append, charIdx, sz_cons]
    rw [ih]
    simp [Nat.add_assoc]

theorem prevAt (pre : List Char) (c : Char) (rest : List Char) (o : Nat) :
    String.Pos.Raw.utf8PrevAux (pre ++ c :: rest) ⟨o⟩ ⟨o + (sz pre + c.utf8Size)⟩ = ⟨o + sz pre⟩ := by
  induction pre generalizing o with
  | nil =>
    have e2 : (⟨o⟩ : String.Pos.Raw) + c = ⟨o + c.utf8Size⟩ := rfl
    simp only [List.nil_append, String.Pos.Raw.utf8PrevAux, e2, sz_nil, Nat.zero_add]
    rw [if_pos (by simp [String.Pos.Raw.le_iff])]
    rfl
  | cons d pre ih =>
    have hd := Char.utf8Size_pos d
    have hc := Char.utf8Size_pos c
    have e2 : (⟨o⟩ : String.Pos.Raw) + d = ⟨o + d.utf8Size⟩ := rfl
    simp only [List.cons_append, String.Pos.Raw.utf8PrevAux, e2, sz_cons]
    rw [if_neg (by simp [String.Pos.Raw.le_iff]; omega)]
    have e : (⟨o + (d.utf8Size + sz pre + c.utf8Size)⟩ : String.Pos.Raw) = ⟨(o + d.utf8Size) + (sz pre + c.utf8Size)⟩ := by
      congr 1; omega
    rw [e, ih]
    congr 1; omega

theorem searchRevGo_scan (s : String) (pr : Char → Bool) :
    ∀ (rpre rest : List Char), s.toList = rpre.reverse ++ rest →
      searchRevGo s (fun x => (pure (pr (String.Pos.Raw.get s ⟨x⟩)) : EvalM Bool)) (sz rpre.reverse) =
        (pure (((charIdx rpre.reverse 0).reverse.find? (fun x => pr x.2)).map Prod.fst) : EvalM (Option Nat)) := by
  intro rpre
  induction rpre with
  | nil => intro rest h; rw [searchRevGo]; simp [sz, charIdx]
  | cons d rpre ih =>
    intro rest h
    rw [searchRevGo]
    have hd := Char.utf8Size_pos d
    have hpre : (d :: rpre).reverse = rpre.reverse ++ [d] := by simp
    rw [hpre] at h ⊢
    have h' : s.toList = rpre.reverse ++ d :: rest := by rw [h]; simp
    have hpos : sz (rpre.reverse ++ [d]) ≠ 0 := by simp [sz_append]; omega
    rw [dif_neg (by simpa using hpos)]
    have hp : (String.Pos.Raw.prev s (posOf (sz (rpre.reverse ++ [d])))).byteIdx = sz rpre.reverse := by
      have := prevAt rpre.reverse d rest 0
      have e : String.Pos.Raw.prev s (posOf (sz (rpre.reverse ++ [d]))) =
          String.Pos.Raw.utf8PrevAux s.toList ⟨0⟩ ⟨0 + (sz rpre.reverse + d.utf8Size)⟩ := by
        simp [String.Pos.Raw.prev, posOf, sz_append, Nat.add_comm]
      rw [e, h', this]; simp
    have hg := get_at s rpre.reverse (d :: rest) h' (by simp)
    simp only [hp, hg, List.head_cons, pure_bind]
    rw [charIdx_snoc]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.find?_cons]
    by_cases hpd : pr d = true
    · simp [hpd]
    · simp only [Bool.not_eq_true] at hpd
      simp only [hpd]
      simp
      exact ih (d :: rest) h'


theorem charIdx_lt (l : List Char) (o : Nat) : ∀ x ∈ charIdx l o, x.1 < o + sz l := by
  induction l generalizing o with
  | nil => simp [charIdx]
  | cons c cs ih =>
    have := Char.utf8Size_pos c
    intro x hx
    simp only [charIdx, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [sz_cons]; omega
    · have := ih _ x hx; simp [sz_cons]; omega

/- source: runtime/rs/rt.rs
pub fn str_rev_find(s: &str, p: &dyn Fn(char) -> bool, q: &Nat) -> Option<Nat> {
    let i = valid_pos(s, q)?;
    s[..i].char_indices().rev().find(|&(_, c)| p(c)).map(|(j, _)| Nat::from_usize(j))
}
-/
def strRevFind (s : String) (p : Char → Bool) (q : N) : Option N :=
  match validPos s q with
  | none => none
  | some i => ((charIdx (hSliceTo s i).toList 0).reverse.find? (fun x => p x.2)).map (fun x => natOfUsize x.1)

theorem strRevFind_spec (s : String) (pr : Char → Bool) (q : N) (hq : q.Ok)
    (hv : String.Pos.Raw.isValid s ⟨q.val⟩ = true) (hs : s.utf8ByteSize < 2 ^ 63)
    (hit : Nat → EvalM Bool)
    (hh : ∀ x, hit x = pure (pr (String.Pos.Raw.get s ⟨x⟩))) :
    searchRev s q.val hit = (pure ((strRevFind s pr q).map N.val) : EvalM (Option Nat)) ∧
    ∀ r, strRevFind s pr q = some r → r.Ok := by
  obtain ⟨pre, rest, hsplit, hsz, hd⟩ := split_at s q.val hv
  have hvp := validPos_spec s q hq hv hs
  have hfun : hit = fun x => (pure (pr (String.Pos.Raw.get s ⟨x⟩)) : EvalM Bool) := funext hh
  have key := searchRevGo_scan s pr pre.reverse rest (by simpa using hsplit)
  simp only [List.reverse_reverse] at key
  have hsr : String.Pos.Raw.isValid s ⟨q.val⟩ = true := hv
  have e1 : searchRev s q.val hit = searchRevGo s hit q.val := by
    unfold searchRev
    simp [posOf, hsr]
  have e2 : strRevFind s pr q = ((charIdx pre 0).reverse.find? (fun x => pr x.2)).map (fun x => natOfUsize x.1) := by
    have : takeB s.toList q.val = pre := by rw [← hsz, hsplit]; exact takeB_append _ _
    simp only [strRevFind, hvp, hSliceTo, String.toList_ofList, this]
  constructor
  · rw [e1, hfun, ← hsz, key, e2]
    simp [Option.map_map, Function.comp_def, natOfUsize, N.val]
  · intro r hr
    rw [e2] at hr
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hr
    have hmem := List.mem_of_find?_eq_some hx
    have := charIdx_lt pre 0 x (by simpa using hmem)
    have hall : sz s.toList = sz pre + sz rest := by rw [hsplit, sz_append]
    have := (size_str s).symm
    show x.1 < 2 ^ 64
    simp only [sz] at *
    omega


open String.Slice.Pattern.Model in
theorem sw_iff (s p : String) : s.startsWith p = true ↔ ∃ t, s = p ++ t := by
  show s.toSlice.startsWith p = true ↔ _
  rw [String.Slice.Pattern.Model.startsWith_iff]
  rw [String.Slice.Pattern.Model.ForwardStringSearcher.matchesAt_iff_splits]
  simp only [String.Slice.splits_startPos_iff]
  simp
  exact ⟨fun ⟨x, h⟩ => ⟨x, h.symm⟩, fun ⟨x, h⟩ => ⟨x, h.symm⟩⟩

theorem sw_list (s p : String) : s.startsWith p = true ↔ p.toList <+: s.toList := by
  rw [sw_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.toList, by simp⟩
  · rintro ⟨t, h⟩
    refine ⟨String.ofList t, ?_⟩
    apply String.toList_injective
    simp [h]


/-! ### `str_find_str` -/

theorem extract_end (s : String) (pre rest : List Char) (h : s.toList = pre ++ rest) :
    String.Pos.Raw.extract s ⟨sz pre⟩ s.rawEndPos = String.ofList rest := by
  have hsz : sz s.toList = s.utf8ByteSize := (size_str s).symm
  have hall : sz s.toList = sz pre + sz rest := by rw [h, sz_append]
  show (if (⟨sz pre⟩ : String.Pos.Raw).byteIdx ≥ s.rawEndPos.byteIdx then "" else
    String.ofList (String.Pos.Raw.extract.go₁ s.toList ⟨0⟩ ⟨sz pre⟩ s.rawEndPos)) = _
  simp only [String.byteIdx_rawEndPos]
  by_cases h1 : sz pre ≥ s.utf8ByteSize
  · have : rest = [] := by
      cases rest with
      | nil => rfl
      | cons c cs => have := Char.utf8Size_pos c; simp [sz_cons] at hall; omega
    simp [h1, this]
  · have h2 : sz pre < s.utf8ByteSize := by omega
    have g1 := go1 s.toList 0 (sz pre) s.utf8ByteSize h2
    simp only [Nat.zero_add] at g1
    have e : s.rawEndPos = ⟨s.utf8ByteSize⟩ := rfl
    rw [if_neg h1, e, g1]
    have hb : bdy s.toList (sz pre) = true := by
      rw [bdy_iff]; refine ⟨pre.length, ?_⟩; rw [h, List.take_left']; rfl
    have hd : dropB s.toList (sz pre) = rest := by rw [h]; exact dropB_append pre rest
    simp only [hb, show sz pre < sz s.toList by omega, and_self, if_true]
    have g2 := go2 (dropB s.toList (sz pre)) (sz pre) (s.utf8ByteSize - sz pre)
    have e2 : sz pre + (s.utf8ByteSize - sz pre) = s.utf8ByteSize := by omega
    rw [e2] at g2
    rw [hd] at g2 ⊢
    have hbr : bdy rest (s.utf8ByteSize - sz pre) = true := by
      have : s.utf8ByteSize - sz pre = sz rest := by omega
      rw [this]; exact bdy_sz rest
    have hsr : s.utf8ByteSize - sz pre ≤ sz rest := by omega
    rw [g2, if_pos ⟨hbr, hsr⟩]
    have : s.utf8ByteSize - sz pre = sz rest := by omega
    rw [this, takeB_sz]


def hlocS (pat : List Char) (rest : List Char) : Bool := decide (pat <+: rest)

theorem scanF_shift (hloc : List Char → Bool) (cs : List Char) (i : Nat) :
    (scanF hloc cs 0).map (fun j => i + j) = scanF hloc cs i := by
  have key : ∀ (cs : List Char) (d : Nat), (scanF hloc cs d).map (fun j => i + j) = scanF hloc cs (i + d) := by
    intro cs
    induction cs with
    | nil => intro d; simp only [scanF]; split <;> simp
    | cons c cs ih =>
      intro d
      simp only [scanF]
      split
      · simp
      · rw [ih, Nat.add_assoc]
  simpa using key cs 0

-- model: Rust `str::find(&str)` (`&str` pattern): the byte offset of the first occurrence of `pat` in the string (the end counts for the empty pattern, which occurs everywhere), `None` if it does not occur. UTF-8 is self-synchronising, so a byte-level occurrence is a character-boundary one.
def hFindStr (t pat : String) : Option Nat := scanF (hlocS pat.toList) t.toList 0

/- source: runtime/rs/rt.rs
pub fn str_find_str(s: &str, pat: &str, q: &Nat) -> Option<Nat> {
    let i = valid_pos(s, q)?;
    s[i..].find(pat).map(|j| Nat::from_usize(i + j))
}
-/
def strFindStr (s pat : String) (q : N) : Option N :=
  match validPos s q with
  | none => none
  | some i => (hFindStr (hSliceFrom s i) pat).map (fun j => natOfUsize (i + j))

theorem strFindStr_spec (s pat : String) (q : N) (hq : q.Ok)
    (hv : String.Pos.Raw.isValid s ⟨q.val⟩ = true) (hs : s.utf8ByteSize < 2 ^ 63)
    (hit : Nat → EvalM Bool)
    (hh : ∀ x, hit x = pure (decide ((String.Pos.Raw.extract s ⟨x⟩ s.rawEndPos).startsWith pat = true))) :
    searchFwd s q.val hit = (pure ((strFindStr s pat q).map N.val) : EvalM (Option Nat)) ∧
    ∀ r, strFindStr s pat q = some r → r.Ok := by
  obtain ⟨pre, rest, hsplit, hsz, hd⟩ := split_at s q.val hv
  have hvp := validPos_spec s q hq hv hs
  have hfun : hit = fun x => (pure (decide ((String.Pos.Raw.extract s ⟨x⟩ s.rawEndPos).startsWith pat = true)) : EvalM Bool) :=
    funext hh
  have key := searchFwdGo_scan s (fun x => decide ((String.Pos.Raw.extract s ⟨x⟩ s.rawEndPos).startsWith pat = true))
    (hlocS pat.toList) (by
      intro pre' rest' h'
      rw [extract_end s pre' rest' h']
      simp only [hlocS, sw_list, String.toList_ofList]) rest pre hsplit
  have key' : searchFwdGo s (fun x => (pure (decide ((String.Pos.Raw.extract s ⟨x⟩ s.rawEndPos).startsWith pat = true)) : EvalM Bool)) q.val
      = (pure (scanF (hlocS pat.toList) rest q.val) : EvalM (Option Nat)) := by
    rw [← hsz]; exact key
  have hsr : String.Pos.Raw.isValid s ⟨q.val⟩ = true := hv
  have e1 : searchFwd s q.val hit = searchFwdGo s hit q.val := by
    unfold searchFwd
    simp [posOf, hsr]
  have e2 : strFindStr s pat q = (scanF (hlocS pat.toList) rest q.val).map natOfUsize := by
    simp only [strFindStr, hvp, hSliceFrom, hFindStr, String.toList_ofList, hd]
    rw [← scanF_shift (hlocS pat.toList) rest q.val]
    simp [Option.map_map, Function.comp_def]
  constructor
  · rw [e1, hfun, key', e2]
    simp [Option.map_map, Function.comp_def, natOfUsize, N.val]
  · intro r hr
    rw [e2] at hr
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hr
    have := scanF_le _ _ _ _ hx
    have hall : sz s.toList = sz pre + sz rest := by rw [hsplit, sz_append]
    have := (size_str s).symm
    show x < 2 ^ 64
    simp only [sz] at *
    omega


/-! ### `str_contains` -/

-- model: Rust `str::contains(&str)`: true iff the pattern occurs as a substring (the empty pattern occurs everywhere). UTF-8 is self-synchronising, so a byte-level occurrence is a character-level one.
def hContains (s p : String) : Bool := decide (p.toList <:+: s.toList)

/- source: runtime/rs/rt.rs
pub fn str_contains(s: &str, p: &str) -> bool {
    s.contains(p)
}
-/
def strContains (s p : String) : Bool := hContains s p

theorem strContains_spec (s p : String) : strContains s p = String.contains s p := by
  apply Bool.eq_iff_iff.2
  simp [strContains, hContains]

end Correctness.Runtime.RustStr
