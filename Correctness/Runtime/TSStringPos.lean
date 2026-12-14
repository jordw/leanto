import Correctness.Runtime.TSStringUtf8

/-!
# `runtime/ts/runtime.ts`: the UTF-8 position functions equal Lean's (M4, strings, part 3)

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

/-- Every byte of a string's UTF-8 form is a first byte or a continuation byte. -/
theorem bytesL_lt (xs : List Char) : ∀ b ∈ bytesL xs, b < 0xF8 := by
  induction xs with
  | nil => simp [bytesL_nil]
  | cons c cs ih =>
    intro b hb
    rw [bytesL_cons', List.mem_append] at hb
    rcases hb with hb | hb
    · obtain ⟨l, t, h, -, hl, ht, -⟩ := encShape c
      rw [h] at hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hl
      · exact (ht b hb).2
    · exact ih b hb

/-! ## The view of the UTF-8 copy -/

/-- -- model: `u[i]! & 0xC0` on a `Uint8Array` `u` (see the file header): the byte, or `0` past
the end. -/
def byteAt (B : List Nat) (i : Nat) : Nat := B.getD i 0

/-- `charStart(u, i)` of the runtime, over the bytes the copy stands for. -/
def charStartB (B : List Nat) (i : Nat) : Bool := !decide (byteAt B i &&& 0xC0 = 0x80)

/- source: runtime/ts/runtime.ts
function charStart(u: Uint8Array | null, i: number): boolean {
  return u === null || (u[i]! & 0xC0) !== 0x80;
}
-/
def charStart (u : Option (List Nat)) (i : Nat) : Bool :=
  match u with
  | none => true
  | some B => charStartB B i

theorem ascii_lt (xs : List Char) (h : (enc xs).all (fun x => decide (x < 0x80)) = true) :
    ∀ b ∈ bytesL xs, b < 0x80 := by
  rw [← ascii_bytes xs h]
  intro b hb
  have := List.all_eq_true.1 h b hb
  simpa using this

theorem getD_lt_of_lt (B : List Nat) (n : Nat) (h : ∀ b ∈ B, b < n) (hn : 0 < n) (i : Nat) :
    B.getD i 0 < n := by
  by_cases hi : i < B.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact hn

/-- The view: for the string `enc xs`, the size and the character starts the runtime computes are
those of the bytes Lean stores. -/
theorem view_size (xs : List Char) : strUtf8Size (enc xs) = (bytesL xs).length := by
  rw [strUtf8Size_eq, bytesOf_enc]

theorem view_charStart (xs : List Char) (i : Nat) :
    charStart (utf8Of (enc xs)) i = charStartB (bytesL xs) i := by
  unfold charStart
  by_cases h : (enc xs).all (fun x => decide (x < 0x80)) = true
  · have hu : utf8Of (enc xs) = none := by unfold utf8Of; simp [h]
    rw [hu]
    simp only
    have := getD_lt_of_lt _ 0x80 (ascii_lt xs h) (by omega) i
    have key : ∀ b, b < 0x80 → ¬ (b &&& 0xC0 = 0x80) := by decide
    unfold charStartB byteAt
    have := key _ this
    simp only [this, decide_false, Bool.not_false]
  · have hu : utf8Of (enc xs) = some (utf8Encode (enc xs)) := by unfold utf8Of; simp [h]
    rw [hu]
    simp only
    have e : utf8Encode (enc xs) = bytesL xs := by
      have := bytesOf_enc xs
      unfold bytesOf at this
      rw [hu] at this
      exact this
    rw [e]

/-! ## `strIsValid` -/

theorem getD_map (a : Array UInt8) (p : Nat) (h : p < a.size) :
    (a.toList.map UInt8.toNat).getD p 0 = a[p].toNat := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The byte Lean stores at `p` is the one the view reads. -/
theorem byteAt_getUTF8Byte (xs : List Char) (p : Nat) (h' : (⟨p⟩ : String.Pos.Raw) < (String.ofList xs).rawEndPos) :
    byteAt (bytesL xs) p = ((String.ofList xs).getUTF8Byte ⟨p⟩ h').toNat := by
  have h : p < (String.ofList xs).toByteArray.data.size := by
    have h1 : p < (String.ofList xs).utf8ByteSize := by simpa [String.Pos.Raw.lt_iff] using h'
    rw [← String.size_toByteArray] at h1
    exact h1
  unfold byteAt bytesL
  rw [String.getUTF8Byte_eq_getElem]
  exact getD_map _ _ h

private theorem first_iff : ∀ b : UInt8, b.toNat < 0xF8 →
    (b.IsUTF8FirstByte ↔ ¬ (b.toNat &&& 0xC0 = 0x80)) := by
  unfold UInt8.IsUTF8FirstByte; decide

/- source: runtime/ts/runtime.ts
export function strIsValid(s: string, p: bigint): boolean {
  const u = utf8Of(s);
  const n = u === null ? s.length : u.length;
  return p === BigInt(n) || (p < BigInt(n) && charStart(u, Number(p)));
}
-/
def strIsValid (A : Units) (p : Nat) : Bool :=
  let u := utf8Of A
  let n := match u with | none => A.length | some u => u.length
  decide (p = n) || (decide (p < n) && charStart u p)

/-- `strIsValid` is `String.Pos.Raw.isValid`. -/
theorem strIsValid_correct (xs : List Char) (p : Nat) :
    strIsValid (enc xs) p = String.Pos.Raw.isValid (String.ofList xs) ⟨p⟩ := by
  have hn : (match utf8Of (enc xs) with | none => (enc xs).length | some u => u.length) =
      (String.ofList xs).utf8ByteSize := by
    have := strUtf8Size_correct xs
    unfold strUtf8Size at this
    exact this
  unfold strIsValid
  simp only [hn, view_charStart]
  have hlt : ((⟨p⟩ : String.Pos.Raw) < (String.ofList xs).rawEndPos) ↔ p < (String.ofList xs).utf8ByteSize := by
    simp [String.Pos.Raw.lt_iff]
  unfold String.Pos.Raw.isValid
  by_cases h : p < (String.ofList xs).utf8ByteSize
  · have h' := hlt.2 h
    simp only [h', ↓reduceDIte]
    have hb := byteAt_getUTF8Byte xs p h'
    have hb8 : ((String.ofList xs).getUTF8Byte ⟨p⟩ h').toNat < 0xF8 := by
      rw [← hb]
      unfold byteAt
      exact getD_lt_of_lt _ 0xF8 (bytesL_lt xs) (by omega) p
    have := first_iff _ hb8
    rw [← hb] at this
    have hne : p ≠ (String.ofList xs).utf8ByteSize := by omega
    simp only [hne, decide_false, h, decide_true, Bool.true_and, Bool.false_or]
    unfold charStartB
    rw [← decide_not]
    exact (decide_eq_decide.2 this).symm
  · have h' : ¬ ((⟨p⟩ : String.Pos.Raw) < (String.ofList xs).rawEndPos) := fun x => h (hlt.1 x)
    simp only [h', ↓reduceDIte]
    simp only [h, decide_false, Bool.false_and, Bool.or_false]
    simp [String.Pos.Raw.ext_iff]

end Correctness.Runtime.TSString
