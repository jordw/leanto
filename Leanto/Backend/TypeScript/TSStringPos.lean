import Leanto.Backend.TypeScript.TSStringUtf8
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `Leanto/Backend/TypeScript/rt.ts`: the UTF-8 position functions equal Lean's (M4, strings, part 3)

`strIsValid`, `strGet`, `strPrev` and `strExtract` read a string at a *byte* offset, as Lean's
`String.Pos.Raw.isValid/get/prev/extract` do. The runtime reads a UTF-8 copy of the string
(`utf8Of`, `TSStringUtf8.lean`; `null` for an ASCII string, whose UTF-16 units are its bytes).
Here the copy is modelled by `bytesOf A`, which is `bytesL xs` (the bytes Lean stores) for the
string `enc xs`: the view lemma `view_charStart`.

Host model (trusted, `-- model:`):
* `jsAnd` is `a & b` on numbers below 2^31, the bitwise AND of ECMA-262 (Number::bitwiseAND on
  ToInt32 values), which on such values is `Nat`'s `&&&`; `u[i]!` on a `Uint8Array` past the end
  is `undefined`, and `undefined & m` is `0` (ToInt32(undefined) = 0), which is `getD 0`.
* `utf8Decode` is `new TextDecoder("utf-8", { ignoreBOM: true }).decode(bytes)` (WHATWG
  Encoding, UTF-8 decoder): on well-formed UTF-8 the string of the code points those bytes
  encode, on anything else U+FFFD substitutions. It is modelled by Lean's `String.fromUTF8Lossy`,
  which is the same function on well-formed input; every proof below calls it only on
  well-formed input (the bytes of a Lean string's characters), so the substitution rules,
  where the two could differ, are never reached.
* `Uint8Array.prototype.subarray(b, e)` and `String.prototype.slice(b, e)` for `0 ≤ b ≤ e`:
  the elements (units) from `b` up to `e`, clipped to the length (ECMA-262, `%TypedArray%` and
  `String.prototype.slice`).
-/

namespace Correctness.Runtime.TSString

/-! ## Bytes of a character -/

/-- A UTF-8 continuation byte: `10xxxxxx`. -/
def cont (b : Nat) : Prop := b &&& 0xC0 = 0x80

/-- The width of the character a lead byte starts, as the runtime reads it
(`b < 0x80 ? 1 : b < 0xE0 ? 2 : b < 0xF0 ? 3 : 4`). -/
def width (b : Nat) : Nat := if b < 0x80 then 1 else if b < 0xE0 then 2 else if b < 0xF0 then 3 else 4

/-- The bytes of one character. -/
def encBytes (c : Char) : List Nat := (String.utf8EncodeChar c).map UInt8.toNat

private theorem lead1 : ∀ x : UInt8, x.toNat < 0x80 →
    ¬ (x.toNat &&& 0xC0 = 0x80) ∧ width x.toNat = 1 := by
  unfold width; decide
private theorem lead2 : ∀ x : UInt8, ¬ ((x &&& 0x1f ||| 0xc0).toNat &&& 0xC0 = 0x80) ∧
    width (x &&& 0x1f ||| 0xc0).toNat = 2 ∧ (x &&& 0x1f ||| 0xc0).toNat < 0xF8 := by
  unfold width; decide
private theorem lead3 : ∀ x : UInt8, ¬ ((x &&& 0x0f ||| 0xe0).toNat &&& 0xC0 = 0x80) ∧
    width (x &&& 0x0f ||| 0xe0).toNat = 3 ∧ (x &&& 0x0f ||| 0xe0).toNat < 0xF8 := by
  unfold width; decide
private theorem lead4 : ∀ x : UInt8, ¬ ((x &&& 0x07 ||| 0xf0).toNat &&& 0xC0 = 0x80) ∧
    width (x &&& 0x07 ||| 0xf0).toNat = 4 ∧ (x &&& 0x07 ||| 0xf0).toNat < 0xF8 := by
  unfold width; decide
private theorem tail1 : ∀ x : UInt8, (x &&& 0x3f ||| 0x80).toNat &&& 0xC0 = 0x80 ∧
    (x &&& 0x3f ||| 0x80).toNat < 0xF8 := by decide

/-- The bytes of a character: a lead byte (not a continuation byte, which tells the width) and
`size - 1` continuation bytes. -/
theorem encShape (c : Char) : ∃ l t, encBytes c = l :: t ∧
    ¬ cont l ∧ l < 0xF8 ∧ (∀ x ∈ t, cont x ∧ x < 0xF8) ∧ t.length + 1 = c.utf8Size ∧
    width l = c.utf8Size := by
  unfold encBytes cont
  rcases Char.utf8Size_eq c with h | h | h | h
  · rw [String.utf8EncodeChar_eq_singleton h]
    have h1 : c.val.toUInt8.toNat < 0x80 := by
      have := Char.utf8Size_eq_one_iff.1 h
      rw [UInt32.toNat_toUInt8]
      have : c.val.toNat ≤ 127 := by simpa [UInt32.le_iff_toNat_le] using this
      omega
    have := lead1 _ h1
    exact ⟨_, [], by simp, this.1, by omega, by simp, by simp [h], by rw [this.2, h]⟩
  · rw [String.utf8EncodeChar_eq_cons_cons h]
    refine ⟨_, _, rfl, (lead2 _).1, (lead2 _).2.2, ?_, by simp [h], by rw [(lead2 _).2.1, h]⟩
    simpa using tail1 _
  · rw [String.utf8EncodeChar_eq_cons_cons_cons h]
    refine ⟨_, _, rfl, (lead3 _).1, (lead3 _).2.2, ?_, by simp [h], by rw [(lead3 _).2.1, h]⟩
    intro x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact tail1 _
  · rw [String.utf8EncodeChar_eq_cons_cons_cons_cons h]
    refine ⟨_, _, rfl, (lead4 _).1, (lead4 _).2.2, ?_, by simp [h], by rw [(lead4 _).2.1, h]⟩
    intro x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact tail1 _

theorem encBytes_length (c : Char) : (encBytes c).length = c.utf8Size := by
  obtain ⟨l, t, h, -, -, -, h3, -⟩ := encShape c
  rw [h]; simp [h3]

theorem bytesL_cons' (c : Char) (cs : List Char) : bytesL (c :: cs) = encBytes c ++ bytesL cs :=
  bytesL_cons c cs

theorem bytesL_length (xs : List Char) : (bytesL xs).length = (String.ofList xs).utf8ByteSize := by
  unfold bytesL
  rw [List.length_map, ← String.size_toByteArray]
  rfl

/-! ## The view of the UTF-8 copy -/

/-- -- model: `u[i]! & 0xC0` on a `Uint8Array` `u` (see the file header): the byte, or `0` past
the end. -/
def byteAt (B : List Nat) (i : Nat) : Nat := B.getD i 0

/-- `charStart(u, i)` of the runtime, over the bytes the copy stands for. -/
def charStartB (B : List Nat) (i : Nat) : Bool := !decide (byteAt B i &&& 0xC0 = 0x80)

/-! ## `strGet` -/

/-- -- model: `new TextDecoder("utf-8", { ignoreBOM: true }).decode(u)` on the bytes `bs`
(WHATWG Encoding, UTF-8 decoder), as `String.fromUTF8Lossy` (see the file header). -/
def utf8DecodeM (bs : List Nat) : Units :=
  enc (String.fromUTF8Lossy ⟨(bs.map UInt8.ofNat).toArray⟩).toList

theorem utf8DecodeM_bytesL (xs : List Char) : utf8DecodeM (bytesL xs) = enc xs := by
  unfold utf8DecodeM bytesL
  have : ((((String.ofList xs).toByteArray.data.toList.map UInt8.toNat)).map UInt8.ofNat).toArray
      = (String.ofList xs).toByteArray.data := by
    simp [List.map_map, Function.comp_def]
  rw [this]
  have h2 : (⟨(String.ofList xs).toByteArray.data⟩ : ByteArray) = (String.ofList xs).toByteArray := rfl
  rw [h2, String.fromUTF8Lossy_toByteArray]
  simp

instance : DecidablePred cont := fun b => inferInstanceAs (Decidable (b &&& 0xC0 = 0x80))

def strGetB (B : List Nat) (p : Nat) : Units :=
  if B.length ≤ p then enc ['A']
  else if cont (byteAt B p) then enc ['A']
  else utf8DecodeM ((B.drop p).take (width (byteAt B p)))

theorem byteAt_append_right (E B : List Nat) (p : Nat) : byteAt (E ++ B) (E.length + p) = byteAt B p := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp

theorem strGetB_append (E B : List Nat) (p : Nat) : strGetB (E ++ B) (E.length + p) = strGetB B p := by
  unfold strGetB
  rw [byteAt_append_right]
  have e1 : (E ++ B).length ≤ E.length + p ↔ B.length ≤ p := by simp
  have e2 : (E ++ B).drop (E.length + p) = B.drop p := by
    rw [List.drop_append, List.drop_of_length_le (by omega)]; simp
  rw [e2]
  simp only [e1]

theorem gu_lt (xs : List Char) (i p : Nat) (h : p < i) :
    String.Pos.Raw.utf8GetAux xs ⟨i⟩ ⟨p⟩ = default := by
  induction xs generalizing i with
  | nil => simp [String.Pos.Raw.utf8GetAux]
  | cons c cs ih =>
    simp only [String.Pos.Raw.utf8GetAux]
    have hne : ¬ ((⟨i⟩ : String.Pos.Raw) = ⟨p⟩) := by intro h'; cases h'; omega
    simp only [hne, ↓reduceIte]
    exact ih (i + c.utf8Size) (by omega)

theorem byteAt_cons_tail (l : Nat) (t B : List Nat) (p : Nat) (h : 0 < p) (hp : p < t.length + 1) :
    byteAt (l :: t ++ B) p = byteAt t (p - 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  unfold byteAt
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show q < t.length by omega)]

theorem getAux (xs : List Char) : ∀ (i p : Nat),
    enc [String.Pos.Raw.utf8GetAux xs ⟨i⟩ ⟨i + p⟩] = strGetB (bytesL xs) p := by
  induction xs with
  | nil =>
    intro i p
    simp [String.Pos.Raw.utf8GetAux, bytesL_nil, strGetB]
  | cons c cs ih =>
    intro i p
    obtain ⟨l, t, hE, hl, -, ht, hlen, hw⟩ := encShape c
    have hB : bytesL (c :: cs) = (l :: t) ++ bytesL cs := by rw [bytesL_cons', hE]
    have hlen' : (l :: t).length = c.utf8Size := by simp [hlen]
    simp only [String.Pos.Raw.utf8GetAux]
    by_cases hp0 : p = 0
    · subst hp0
      simp only [Nat.add_zero, ↓reduceIte]
      rw [hB]
      unfold strGetB
      have hne : ¬ ((l :: t) ++ bytesL cs).length ≤ 0 := by simp
      have h0 : byteAt ((l :: t) ++ bytesL cs) 0 = l := by simp [byteAt]
      simp only [hne, h0, hl, hw, ↓reduceIte]
      have : (((l :: t) ++ bytesL cs).drop 0).take c.utf8Size = bytesL [c] := by
        rw [← hlen']
        simp [bytesL_cons', bytesL_nil, hE]
      rw [this, utf8DecodeM_bytesL]
    · have hne : ¬ ((⟨i⟩ : String.Pos.Raw) = ⟨i + p⟩) := by intro h'; have := congrArg String.Pos.Raw.byteIdx h'; simp at this; omega
      simp only [hne, ↓reduceIte]
      by_cases hs : p < c.utf8Size
      · rw [gu_lt cs _ _ (by show i + p < i + c.utf8Size; omega)]
        rw [hB]
        unfold strGetB
        have hlt : ¬ ((l :: t) ++ bytesL cs).length ≤ p := by simp; omega
        simp only [hlt, ↓reduceIte]
        rw [byteAt_cons_tail _ _ _ _ (by omega) (by omega)]
        have hmem : byteAt t (p - 1) ∈ t := by
          unfold byteAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hlen'; omega)]
          simp
        simp only [(ht _ hmem).1, ↓reduceIte]
        rfl
      · obtain ⟨q, rfl⟩ : ∃ q, p = c.utf8Size + q := ⟨p - c.utf8Size, by omega⟩
        have e : i + (c.utf8Size + q) = (i + c.utf8Size) + q := by omega
        rw [e]
        show enc [String.Pos.Raw.utf8GetAux cs ⟨i + c.utf8Size⟩ ⟨i + c.utf8Size + q⟩] = _
        rw [ih, hB, ← hlen', strGetB_append]

/-! ## `strPrev` -/

theorem charStartB_nil (i : Nat) : charStartB [] i = true := by
  simp [charStartB, byteAt]

theorem charStartB_zero (cs : List Char) : charStartB (bytesL cs) 0 = true := by
  cases cs with
  | nil => rw [bytesL_nil]; exact charStartB_nil 0
  | cons c cs =>
    obtain ⟨l, t, hE, hl, -⟩ := encShape c
    rw [bytesL_cons', hE]
    unfold charStartB byteAt
    simp only [List.cons_append, List.getD_cons_zero]
    simpa [cont] using hl

theorem charStartB_append_right (E B : List Nat) (j : Nat) :
    charStartB (E ++ B) (E.length + j) = charStartB B j := by
  unfold charStartB; rw [byteAt_append_right]

/-! ## `strExtract` -/

/-- `const end = e < n && charStart(u, e) ? e : n`. -/
def endB (B : List Nat) (e : Nat) : Nat :=
  if e < B.length ∧ charStartB B e = true then e else B.length

/-- The bytes `strExtract` reads, when `b < e`. -/
def exB (B : List Nat) (b e : Nat) : List Nat :=
  if B.length ≤ b ∨ charStartB B b = false then [] else (B.drop b).take (endB B e - b)

theorem raw_add (i : Nat) (c : Char) : (⟨i⟩ : String.Pos.Raw) + c = ⟨i + c.utf8Size⟩ := rfl

theorem charStartB_enc_zero (c : Char) (B : List Nat) : charStartB (encBytes c ++ B) 0 = true := by
  obtain ⟨l, t, hE, hl, -⟩ := encShape c
  rw [hE]
  unfold charStartB byteAt
  simpa [cont] using hl

theorem charStartB_enc_mid (c : Char) (B : List Nat) (j : Nat) (h0 : 0 < j) (hj : j < c.utf8Size) :
    charStartB (encBytes c ++ B) j = false := by
  obtain ⟨l, t, hE, hl, -, ht, hlen, -⟩ := encShape c
  rw [hE]
  unfold charStartB
  rw [byteAt_cons_tail _ _ _ _ h0 (by omega)]
  have hmem : byteAt t (j - 1) ∈ t := by
    unfold byteAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp
  simp [(ht _ hmem).1]
  exact (ht _ hmem).1

theorem go₂_lt (xs : List Char) : ∀ (i e : Nat), e < i →
    String.Pos.Raw.extract.go₂ xs ⟨i⟩ ⟨e⟩ = xs := by
  induction xs with
  | nil => intros; simp [String.Pos.Raw.extract.go₂]
  | cons c cs ih =>
    intro i e h
    have hne : ¬ ((⟨i⟩ : String.Pos.Raw) = ⟨e⟩) := by intro h'; cases h'; omega
    simp only [String.Pos.Raw.extract.go₂, hne, ↓reduceIte, raw_add]
    rw [ih (i + c.utf8Size) e (by omega)]

theorem go₁_lt (xs : List Char) : ∀ (i b e : Nat), b < i →
    String.Pos.Raw.extract.go₁ xs ⟨i⟩ ⟨b⟩ ⟨e⟩ = [] := by
  induction xs with
  | nil => intros; simp [String.Pos.Raw.extract.go₁]
  | cons c cs ih =>
    intro i b e h
    have hne : ¬ ((⟨i⟩ : String.Pos.Raw) = ⟨b⟩) := by intro h'; cases h'; omega
    simp only [String.Pos.Raw.extract.go₁, hne, ↓reduceIte, raw_add]
    exact ih (i + c.utf8Size) b e (by omega)

theorem endB_append (E B : List Nat) (q : Nat) :
    endB (E ++ B) (E.length + q) = E.length + endB B q := by
  unfold endB
  rw [charStartB_append_right]
  by_cases h : q < B.length ∧ charStartB B q = true
  · have : E.length + q < (E ++ B).length ∧ charStartB B q = true := ⟨by simp; omega, h.2⟩
    simp only [h, this, and_self, ↓reduceIte]
  · have : ¬ (E.length + q < (E ++ B).length ∧ charStartB B q = true) := by
      intro ⟨h1, h2⟩; apply h; refine ⟨?_, h2⟩; simp at h1; omega
    simp only [h, this, ↓reduceIte]; simp

theorem go₂_eq (xs : List Char) : ∀ (i e : Nat),
    bytesL (String.Pos.Raw.extract.go₂ xs ⟨i⟩ ⟨i + e⟩) = (bytesL xs).take (endB (bytesL xs) e) := by
  induction xs with
  | nil => intro i e; simp [String.Pos.Raw.extract.go₂, bytesL_nil, endB]
  | cons c cs ih =>
    intro i e
    by_cases he0 : e = 0
    · subst he0
      simp only [Nat.add_zero, String.Pos.Raw.extract.go₂, ↓reduceIte, bytesL_nil]
      have : endB (bytesL (c :: cs)) 0 = 0 := by
        unfold endB
        have h1 := charStartB_enc_zero c (bytesL cs)
        rw [← bytesL_cons'] at h1
        simp [h1]
      rw [this]; rfl
    · have hne : ¬ ((⟨i⟩ : String.Pos.Raw) = ⟨i + e⟩) := by
        intro h'; have := congrArg String.Pos.Raw.byteIdx h'; simp at this; omega
      simp only [String.Pos.Raw.extract.go₂, hne, ↓reduceIte, raw_add]
      by_cases hs : e < c.utf8Size
      · rw [go₂_lt cs _ _ (by omega)]
        have : endB (bytesL (c :: cs)) e = (bytesL (c :: cs)).length := by
          unfold endB
          have hc := charStartB_enc_mid c (bytesL cs) e (by omega) hs
          rw [← bytesL_cons'] at hc
          simp [hc]
        rw [this, List.take_length]
      · obtain ⟨q, rfl⟩ : ∃ q, e = c.utf8Size + q := ⟨e - c.utf8Size, by omega⟩
        have eq : i + (c.utf8Size + q) = (i + c.utf8Size) + q := by omega
        rw [eq]
        have ih' := ih (i + c.utf8Size) q
        rw [bytesL_cons', ← encBytes_length c] at *
        rw [ih', bytesL_cons', endB_append]
        rw [List.take_append, List.take_of_length_le (show (encBytes c).length ≤ _ by omega),
          Nat.add_sub_cancel_left]

theorem exB_append (c : Char) (B : List Nat) (b' e' : Nat) :
    exB (encBytes c ++ B) (c.utf8Size + b') (c.utf8Size + e') = exB B b' e' := by
  have hl := encBytes_length c
  unfold exB
  rw [← hl, endB_append, charStartB_append_right]
  have e1 : (encBytes c ++ B).length ≤ (encBytes c).length + b' ↔ B.length ≤ b' := by simp
  rw [List.drop_append (l₁ := encBytes c) (i := (encBytes c).length + b') ]
  rw [List.drop_of_length_le (by omega)]
  simp only [e1, show (encBytes c).length + b' - (encBytes c).length = b' by omega,
    show (encBytes c).length + endB B e' - ((encBytes c).length + b') = endB B e' - b' by omega,
    List.nil_append]

theorem go₁_eq (xs : List Char) : ∀ (i b e : Nat), b < e →
    bytesL (String.Pos.Raw.extract.go₁ xs ⟨i⟩ ⟨i + b⟩ ⟨i + e⟩) = exB (bytesL xs) b e := by
  induction xs with
  | nil => intro i b e _; simp [String.Pos.Raw.extract.go₁, bytesL_nil, exB]
  | cons c cs ih =>
    intro i b e hbe
    by_cases hb0 : b = 0
    · subst hb0
      simp only [Nat.add_zero, String.Pos.Raw.extract.go₁, ↓reduceIte]
      have := go₂_eq (c :: cs) i e
      have h1 := charStartB_enc_zero c (bytesL cs)
      rw [← bytesL_cons'] at h1
      rw [this]
      unfold exB
      have h2 : ¬ ((bytesL (c :: cs)).length ≤ 0) := by
        have := Char.utf8Size_pos c
        rw [bytesL_cons']; simp [encBytes_length]; omega
      simp [h1, h2]
    · have hne : ¬ ((⟨i⟩ : String.Pos.Raw) = ⟨i + b⟩) := by
        intro h'; have := congrArg String.Pos.Raw.byteIdx h'; simp at this; omega
      simp only [String.Pos.Raw.extract.go₁, hne, ↓reduceIte, raw_add]
      by_cases hs : b < c.utf8Size
      · rw [go₁_lt cs _ _ _ (by omega)]
        have hc := charStartB_enc_mid c (bytesL cs) b (by omega) hs
        rw [← bytesL_cons'] at hc
        simp [exB, hc, bytesL_nil]
      · obtain ⟨q, rfl⟩ : ∃ q, b = c.utf8Size + q := ⟨b - c.utf8Size, by omega⟩
        obtain ⟨r, rfl⟩ : ∃ r, e = c.utf8Size + r := ⟨e - c.utf8Size, by omega⟩
        have eq1 : i + (c.utf8Size + q) = (i + c.utf8Size) + q := by omega
        have eq2 : i + (c.utf8Size + r) = (i + c.utf8Size) + r := by omega
        rw [eq1, eq2, ih _ _ _ (by omega), bytesL_cons', exB_append]

theorem extract_toList (xs : List Char) (b e : Nat) (h : b < e) :
    (String.Pos.Raw.extract (String.ofList xs) ⟨b⟩ ⟨e⟩).toList =
      String.Pos.Raw.extract.go₁ xs ⟨0⟩ ⟨0 + b⟩ ⟨0 + e⟩ := by
  unfold String.Pos.Raw.extract
  have : ¬ ((⟨b⟩ : String.Pos.Raw).byteIdx ≥ (⟨e⟩ : String.Pos.Raw).byteIdx) := by simp; omega
  simp only [this, ↓reduceIte, String.toList_ofList, Nat.zero_add]
  rfl

end Correctness.Runtime.TSString
