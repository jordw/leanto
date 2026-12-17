import Leanto.Runtime.TSStringUtf8
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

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

theorem byteAt_append_left (E B : List Nat) (p : Nat) (h : p < E.length) : byteAt (E ++ B) p = byteAt E p := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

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

theorem utf8Of_cases (xs : List Char) :
    (utf8Of (enc xs) = none ∧ enc xs = bytesL xs ∧ ∀ b ∈ bytesL xs, b < 0x80) ∨
    utf8Of (enc xs) = some (bytesL xs) := by
  by_cases h : (enc xs).all (fun x => decide (x < 0x80)) = true
  · left
    exact ⟨by unfold utf8Of; simp [h], ascii_bytes xs h, ascii_lt xs h⟩
  · right
    have hu : utf8Of (enc xs) = some (utf8Encode (enc xs)) := by unfold utf8Of; simp [h]
    have := bytesOf_enc xs
    unfold bytesOf at this
    rw [hu] at this
    have e : utf8Encode (enc xs) = bytesL xs := this
    rw [hu, e]

theorem decode_ascii (b : Nat) (hb : b < 0x80) : utf8DecodeM [b] = [b] := by
  obtain ⟨c, hc⟩ : ∃ c : Char, c.val.toNat = b :=
    ⟨Char.ofNat b, ofNat_val_valid b (by unfold Nat.isValidChar; omega)⟩
  have hv : c.utf8Size = 1 := by
    rw [Char.utf8Size_eq_one_iff]
    simp only [UInt32.le_iff_toNat_le]
    simp only [hc]
    show b ≤ 127
    omega
  have h1 : bytesL [c] = [b] := by
    rw [bytesL_cons', bytesL_nil, encBytes, String.utf8EncodeChar_eq_singleton hv]
    simp only [UInt32.toNat_toUInt8, hc, List.map_cons, List.map_nil, List.append_nil]
    congr 1
    omega
  have h2 : enc [c] = [b] := by
    simp only [enc, encCP, hc, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [show b < 0x10000 by omega, ↓reduceIte]
  calc utf8DecodeM [b] = utf8DecodeM (bytesL [c]) := by rw [h1]
    _ = enc [c] := utf8DecodeM_bytesL _
    _ = [b] := h2

/- source: runtime/ts/runtime.ts
export function strGet(s: string, p: bigint): string {
  const u = utf8Of(s);
  const n = u === null ? s.length : u.length;
  if (p >= BigInt(n)) return "A";
  const i = Number(p);
  if (u === null) return s[i]!;
  const b = u[i]!;
  if ((b & 0xC0) === 0x80) return "A";
  const w = b < 0x80 ? 1 : b < 0xE0 ? 2 : b < 0xF0 ? 3 : 4;
  return utf8Decode(u.subarray(i, i + w));
}
-/
def strGet (A : Units) (p : Nat) : Units :=
  let u := utf8Of A
  let n := match u with | none => A.length | some u => u.length
  if n ≤ p then enc ['A']
  else match u with
    | none => [A.getD p 0]
    | some B =>
      let b := byteAt B p
      if cont b then enc ['A'] else utf8DecodeM ((B.drop p).take (width b))

theorem strGet_eq (xs : List Char) (p : Nat) : strGet (enc xs) p = strGetB (bytesL xs) p := by
  unfold strGet
  rcases utf8Of_cases xs with ⟨hu, hA, hlt⟩ | hu
  · simp only [hu]
    rw [hA]
    unfold strGetB
    by_cases hp : (bytesL xs).length ≤ p
    · simp [hp]
    · have hb := hlt _ (List.getElem_mem (by omega : p < (bytesL xs).length))
      have hb' : byteAt (bytesL xs) p < 0x80 := by
        unfold byteAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simpa using hb
      have key : ∀ b, b < 0x80 → ¬ cont b ∧ width b = 1 := by
        unfold cont width; decide
      have hk := key _ hb'
      have e1 : ((bytesL xs).drop p).take 1 = [byteAt (bytesL xs) p] := by
        unfold byteAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        rw [List.drop_eq_getElem_cons (show p < (bytesL xs).length by omega)]; rfl
      simp only [hp, hk.1, hk.2, ↓reduceIte, e1, decide_false, decide_true, Bool.false_eq_true]
      rw [decode_ascii _ hb']
      unfold byteAt
      simp
  · simp only [hu]
    unfold strGetB
    rfl

/-- `strGet` is `String.Pos.Raw.get`: the character starting at byte `p`, else `'A'`. -/
theorem strGet_correct (xs : List Char) (p : Nat) :
    strGet (enc xs) p = enc [String.Pos.Raw.get (String.ofList xs) ⟨p⟩] := by
  rw [strGet_eq]
  have := getAux xs 0 p
  rw [Nat.zero_add] at this
  rw [← this]
  unfold String.Pos.Raw.get
  rw [String.toList_ofList]
  rfl

/-! ## `strPrev` -/

/-- The loop `while (i > 0 && !charStart(u, i)) i--`: the index it stops at. -/
def prevLoop (u : Option (List Nat)) : Nat → Nat
  | 0 => 0
  | i + 1 => if charStart u (i + 1) then i + 1 else prevLoop u i

def prevLoopB (B : List Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if charStartB B (i + 1) then i + 1 else prevLoopB B i

theorem prevLoop_view (xs : List Char) (i : Nat) :
    prevLoop (utf8Of (enc xs)) i = prevLoopB (bytesL xs) i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [prevLoop, prevLoopB, view_charStart, ih]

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

theorem prevLoopB_shift (E B : List Nat) (h0 : charStartB B 0 = true) (j : Nat) :
    prevLoopB (E ++ B) (E.length + j) = E.length + prevLoopB B j := by
  induction j with
  | zero =>
    obtain h | ⟨e, he⟩ : E.length = 0 ∨ ∃ e, E.length = e + 1 := by
      cases hh : E.length with
      | zero => exact Or.inl rfl
      | succ e => exact Or.inr ⟨e, rfl⟩
    · rw [h]; simp [prevLoopB]
    · have hc := charStartB_append_right E B 0
      rw [h0, Nat.add_zero, he] at hc
      rw [Nat.add_zero, he]
      simp [prevLoopB, hc]
  | succ j ih =>
    have e : E.length + (j + 1) = (E.length + j) + 1 := by omega
    rw [e]
    unfold prevLoopB
    have hc := charStartB_append_right E B (j + 1)
    rw [e] at hc
    rw [hc]
    by_cases h : charStartB B (j + 1) = true
    · simp [h]; omega
    · simp only [h, ↓reduceIte]
      rw [ih]
      simp [prevLoopB, h]

theorem prevLoopB_lead (c : Char) (B : List Nat) (j : Nat) (hj : j < c.utf8Size) :
    prevLoopB (encBytes c ++ B) j = 0 := by
  obtain ⟨l, t, hE, hl, -, ht, hlen, -⟩ := encShape c
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold prevLoopB
    have hcont : charStartB (encBytes c ++ B) (j + 1) = false := by
      rw [hE]
      unfold charStartB
      rw [byteAt_cons_tail _ _ _ _ (by omega) (by omega)]
      have hmem : byteAt t j ∈ t := by
        unfold byteAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simp
      simp [(ht _ hmem).1]
      exact (ht _ hmem).1
    simp only [hcont, Bool.false_eq_true, ↓reduceIte]
    exact ih (by omega)

def prevR (B : List Nat) (p : Nat) : Nat :=
  if B.length < p then p - 1 else prevLoopB B (p - 1)

theorem prevAux_eq (xs : List Char) : ∀ (i p : Nat), 0 < p →
    (String.Pos.Raw.utf8PrevAux xs ⟨i⟩ ⟨i + p⟩).byteIdx = i + prevR (bytesL xs) p := by
  induction xs with
  | nil =>
    intro i p hp
    simp [String.Pos.Raw.utf8PrevAux, bytesL_nil, prevR, hp]
    omega
  | cons c cs ih =>
    intro i p hp
    simp only [String.Pos.Raw.utf8PrevAux]
    by_cases hs : p ≤ c.utf8Size
    · have : (⟨i + p⟩ : String.Pos.Raw) ≤ (⟨i⟩ : String.Pos.Raw) + c := by
        simp [String.Pos.Raw.le_iff]; omega
      simp only [this, ↓reduceIte]
      have hnl : ¬ ((bytesL (c :: cs)).length < p) := by
        rw [bytesL_cons', List.length_append, encBytes_length]; omega
      unfold prevR
      simp only [hnl, ↓reduceIte]
      rw [bytesL_cons', prevLoopB_lead c _ (p - 1) (by omega)]
      rfl
    · have hn : ¬ ((⟨i + p⟩ : String.Pos.Raw) ≤ (⟨i⟩ : String.Pos.Raw) + c) := by
        simp [String.Pos.Raw.le_iff]; omega
      simp only [hn, ↓reduceIte]
      obtain ⟨q, rfl⟩ : ∃ q, p = c.utf8Size + q := ⟨p - c.utf8Size, by omega⟩
      have e : i + (c.utf8Size + q) = (i + c.utf8Size) + q := by omega
      rw [e]
      show (String.Pos.Raw.utf8PrevAux cs ⟨i + c.utf8Size⟩ ⟨i + c.utf8Size + q⟩).byteIdx = _
      rw [ih _ _ (by omega)]
      unfold prevR
      rw [bytesL_cons', List.length_append, encBytes_length]
      by_cases h : (bytesL cs).length < q
      · have h2 : c.utf8Size + (bytesL cs).length < c.utf8Size + q := by omega
        simp only [h, h2, ↓reduceIte]; omega
      · have h2 : ¬ (c.utf8Size + (bytesL cs).length < c.utf8Size + q) := by omega
        simp only [h, h2, ↓reduceIte]
        have e2 : c.utf8Size + q - 1 = (encBytes c).length + (q - 1) := by rw [encBytes_length]; omega
        rw [e2, prevLoopB_shift _ _ (charStartB_zero cs), encBytes_length]
        omega

/- source: runtime/ts/runtime.ts
export function strPrev(s: string, p: bigint): bigint {
  const u = utf8Of(s);
  const n = u === null ? s.length : u.length;
  if (p === 0n) return 0n;
  if (p > BigInt(n)) return p - 1n;
  let i = Number(p) - 1;
  while (i > 0 && !charStart(u, i)) i--;
  return BigInt(i);
}
-/
def strPrev (A : Units) (p : Nat) : Nat :=
  let u := utf8Of A
  let n := match u with | none => A.length | some u => u.length
  if p = 0 then 0
  else if n < p then p - 1
  else prevLoop u (p - 1)

/-- `strPrev` is `String.Pos.Raw.prev`. -/
theorem strPrev_correct (xs : List Char) (p : Nat) :
    strPrev (enc xs) p = (String.Pos.Raw.prev (String.ofList xs) ⟨p⟩).byteIdx := by
  have hn : (match utf8Of (enc xs) with | none => (enc xs).length | some u => u.length) =
      (bytesL xs).length := view_size xs
  unfold strPrev
  simp only [hn]
  by_cases hp : p = 0
  · subst hp
    simp
  · simp only [hp, ↓reduceIte]
    have := prevAux_eq xs 0 p (by omega)
    rw [Nat.zero_add] at this
    show _ = (String.Pos.Raw.utf8PrevAux (String.ofList xs).toList ⟨0⟩ ⟨p⟩).byteIdx
    rw [String.toList_ofList, this, Nat.zero_add, prevR]
    by_cases h : (bytesL xs).length < p
    · simp [h]
    · simp only [h, ↓reduceIte, prevLoop_view]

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

theorem bytesL_eq_nil (ys : List Char) (h : bytesL ys = []) : ys = [] := by
  cases ys with
  | nil => rfl
  | cons c cs =>
    have := Char.utf8Size_pos c
    have h2 := congrArg List.length h
    rw [bytesL_cons', List.length_append, encBytes_length] at h2
    simp at h2; omega

theorem ascii_bytes' (ys : List Char) (h : ∀ b ∈ bytesL ys, b < 0x80) : enc ys = bytesL ys := by
  induction ys with
  | nil => simp [enc, bytesL_nil]
  | cons c cs ih =>
    have hcs : ∀ b ∈ bytesL cs, b < 0x80 := fun b hb => h b (by rw [bytesL_cons']; simp [hb])
    obtain ⟨l, t, hE, hl, -, ht, hlen, hw⟩ := encShape c
    have hl0 : l < 0x80 := h l (by rw [bytesL_cons', hE]; simp)
    have hsz : c.utf8Size = 1 := by rw [← hw]; unfold width; simp [hl0]
    have hv : c.val.toNat ≤ 127 := by
      have := Char.utf8Size_eq_one_iff.1 hsz
      simpa [UInt32.le_iff_toNat_le] using this
    rw [enc_cons, bytesL_cons', ih hcs, encBytes, String.utf8EncodeChar_eq_singleton hsz]
    simp only [encCP, show c.val.toNat < 0x10000 by omega, ↓reduceIte, UInt32.toNat_toUInt8,
      List.map_cons, List.map_nil, List.singleton_append, List.cons_append, List.nil_append]
    congr 2
    omega

/- source: runtime/ts/runtime.ts
export function strExtract(s: string, b: bigint, e: bigint): string {
  const u = utf8Of(s);
  const n = u === null ? s.length : u.length;
  if (b >= e || b >= BigInt(n) || !charStart(u, Number(b))) return "";
  const end = e < BigInt(n) && charStart(u, Number(e)) ? Number(e) : n;
  return u === null ? s.slice(Number(b), end) : utf8Decode(u.subarray(Number(b), end));
}
-/
def strExtract (A : Units) (b e : Nat) : Units :=
  let u := utf8Of A
  let n := match u with | none => A.length | some u => u.length
  if e ≤ b ∨ n ≤ b ∨ !charStart u b then []
  else
    let «end» := if e < n ∧ charStart u e then e else n
    match u with
    | none => (A.drop b).take («end» - b)
    | some B => utf8DecodeM ((B.drop b).take («end» - b))

theorem extract_toList (xs : List Char) (b e : Nat) (h : b < e) :
    (String.Pos.Raw.extract (String.ofList xs) ⟨b⟩ ⟨e⟩).toList =
      String.Pos.Raw.extract.go₁ xs ⟨0⟩ ⟨0 + b⟩ ⟨0 + e⟩ := by
  unfold String.Pos.Raw.extract
  have : ¬ ((⟨b⟩ : String.Pos.Raw).byteIdx ≥ (⟨e⟩ : String.Pos.Raw).byteIdx) := by simp; omega
  simp only [this, ↓reduceIte, String.toList_ofList, Nat.zero_add]
  rfl

/-- `strExtract` is `String.Pos.Raw.extract`: the bytes from `b` to `e`; nothing unless `b` starts a
character before `e`, and up to the end if `e` is not a position. -/
theorem strExtract_correct (xs : List Char) (b e : Nat) :
    strExtract (enc xs) b e = enc (String.Pos.Raw.extract (String.ofList xs) ⟨b⟩ ⟨e⟩).toList := by
  have hn : (match utf8Of (enc xs) with | none => (enc xs).length | some u => u.length) =
      (bytesL xs).length := view_size xs
  unfold strExtract
  simp only [hn, view_charStart]
  by_cases hbe : e ≤ b
  · have : ¬ b < e := by omega
    have hx : (String.Pos.Raw.extract (String.ofList xs) ⟨b⟩ ⟨e⟩).toList = [] := by
      unfold String.Pos.Raw.extract
      have : (⟨b⟩ : String.Pos.Raw).byteIdx ≥ (⟨e⟩ : String.Pos.Raw).byteIdx := by simp; omega
      simp [this]
    simp [hbe, hx, enc]
  · have hlt : b < e := by omega
    rw [extract_toList xs b e hlt]
    have key := go₁_eq xs 0 b e hlt
    generalize String.Pos.Raw.extract.go₁ xs ⟨0⟩ ⟨0 + b⟩ ⟨0 + e⟩ = ys at key
    simp only [hbe, false_or]
    have hex : exB (bytesL xs) b e = if (bytesL xs).length ≤ b ∨ (!charStartB (bytesL xs) b) = true then []
        else List.take ((if e < (bytesL xs).length ∧ charStartB (bytesL xs) e = true then e
          else (bytesL xs).length) - b) (List.drop b (bytesL xs)) := by
      unfold exB endB
      by_cases h1 : (bytesL xs).length ≤ b
      · simp [h1]
      · by_cases h2 : charStartB (bytesL xs) b = true
        · simp [h1, h2]
        · simp [h1, h2, Bool.eq_false_iff.2 h2]
    rw [hex] at key
    by_cases hc : (bytesL xs).length ≤ b ∨ (!charStartB (bytesL xs) b) = true
    · simp only [hc, ↓reduceIte] at key ⊢
      rw [bytesL_eq_nil ys key]; rfl
    · simp only [hc, ↓reduceIte] at key ⊢
      rcases utf8Of_cases xs with ⟨hu, hA, hlt0⟩ | hu <;> simp only [hu]
      · rw [hA, ascii_bytes' ys (fun x hx => hlt0 x ?_), ← key]
        rw [key] at hx
        exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
      · rw [← key, utf8DecodeM_bytesL]

/-! ## `utf8` -/

theorem ByteArray_toList_loop (bs : ByteArray) : ∀ (n i : Nat) (r : List UInt8), bs.size - i = n →
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  have hdata : bs.data.toList.length = bs.size := by rw [Array.length_toList]; rfl
  intro n
  induction n with
  | zero =>
    intro i r h
    rw [ByteArray.toList.loop]
    have : ¬ i < bs.size := by omega
    simp only [this, ↓reduceIte]
    rw [List.drop_of_length_le (by omega)]; simp
  | succ n ih =>
    intro i r h
    rw [ByteArray.toList.loop]
    have hi : i < bs.size := by omega
    simp only [hi, ↓reduceIte]
    rw [ih (i + 1) _ (by omega)]
    have hi' : i < bs.data.toList.length := by omega
    rw [List.drop_eq_getElem_cons hi']
    have : bs.get! i = bs.data.toList[i] := by
      simp [ByteArray.get!, Array.getElem!_eq_getD]
      rw [Array.getElem?_eq_getElem (by exact hi)]; rfl
    rw [this]
    simp

theorem ByteArray_toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [ByteArray_toList_loop bs _ 0 [] rfl]
  simp

/- source: runtime/ts/runtime.ts
export function utf8(s: string): bigint[] {
  return Array.from(utf8Encode(s), BigInt);
}
-/
/-- `Array.from(bytes, BigInt)`: the bytes as integers, in order. -/
def utf8 (A : Units) : List Nat := utf8Encode A

/-- `utf8` is `String.toUTF8`: the bytes Lean stores, as the list of `uint 8` the IR evaluator's
`string_to_utf8` builds (`str.toUTF8.toList.map ...`). -/
theorem utf8_correct (xs : List Char) :
    utf8 (enc xs) = ((String.ofList xs).toUTF8.toList.map UInt8.toNat) := by
  unfold utf8
  rw [utf8Encode_enc, String.toUTF8_eq_toByteArray, ByteArray_toList_eq]

end Correctness.Runtime.TSString
