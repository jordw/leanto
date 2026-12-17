import Leanto.Runtime.TSString
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `runtime/ts/runtime.ts`: string positions are UTF-8 byte offsets, as in Lean (M4, strings, part 2)

The position functions read a UTF-8 copy of the string (`utf8Of`); an ASCII string, where
a byte offset is a UTF-16 index, needs none (`null`).

Host model (trusted, `-- model:`): `TextEncoder.encode` (WHATWG Encoding Standard, the UTF-8
encoder: the bytes of each code point, RFC 3629). It is modelled as the bytes Lean stores for
the string with those code points (`String.toByteArray`), which is the same encoding: the
claim that the host's encoder and Lean's `String` agree on well-formed text.
The cache (`utf8Cache`, `lastStr`) is modelled by what it returns: the value computed from an
equal string, which is a function of the string (it is keyed by the string's value, so a
hit returns the bytes computed for an equal one).

Proved: `strUtf8Size` is `String.utf8ByteSize`. Not proved: `strIsValid`, `strGet`, `strPrev`,
`strExtract`, `strFind`, `strRevFind`, `strFindStr` (they need the lead/continuation byte
classes of `String.utf8EncodeChar` and the prefix-sum characterisation of positions).
-/

namespace Correctness.Runtime.TSString

/-- -- model: `new TextEncoder().encode(s)` (WHATWG Encoding, UTF-8 encoder) as the bytes of the
Lean string with the same code points. -/
def utf8Encode (A : Units) : List Nat :=
  ((String.ofList ((decodeCP A).map Char.ofNat)).toByteArray.data.toList).map UInt8.toNat

theorem utf8Encode_enc (xs : List Char) :
    utf8Encode (enc xs) = ((String.ofList xs).toByteArray.data.toList).map UInt8.toNat := by
  unfold utf8Encode
  have := decodeCP_enc xs []
  rw [List.append_nil, decodeCP_nil, List.append_nil] at this
  rw [this]
  simp [List.map_map, Function.comp_def]

/- source: runtime/ts/runtime.ts
function utf8Of(s: string): Uint8Array | null {
  // the same object (or, once, an equal one, which then takes its place)
  if (s === lastStr) {
    lastStr = s;
    return lastUtf8;
  }
  let u = utf8Cache.get(s);
  if (u === undefined) {
    u = /^[^\u0080-\uffff]*$/.test(s) ? null : utf8Encode(s);
    if (utf8Cache.size >= 4) utf8Cache.delete(utf8Cache.keys().next().value as string);
    if (!forgetQueued) {
      forgetQueued = true;
      void Promise.resolve().then(forgetUtf8);
    }
  } else {
    utf8Cache.delete(s);
  }
  utf8Cache.set(s, u);
  lastStr = s;
  lastUtf8 = u;
  return u;
}
-/
/-- The value of `utf8Of s`, ignoring the cache: `null` if no unit is in `\u0080–\uffff`
(the regex), else the UTF-8 bytes. A cache hit returns what the same string computed. -/
def utf8Of (A : Units) : Option (List Nat) :=
  if A.all (fun x => decide (x < 0x80)) then none else some (utf8Encode A)

/-- The bytes `u` stands for, `null` meaning the string's own units (ASCII). -/
def bytesOf (A : Units) : List Nat :=
  match utf8Of A with
  | none => A
  | some u => u

/-- The bytes Lean stores for the string with characters `xs`. -/
def bytesL (xs : List Char) : List Nat :=
  ((String.ofList xs).toByteArray.data.toList).map UInt8.toNat

theorem bytesL_nil : bytesL [] = [] := by
  simp only [bytesL, String.toByteArray_ofList, List.utf8Encode_nil]
  rfl

theorem bytesL_cons (c : Char) (cs : List Char) :
    bytesL (c :: cs) = (String.utf8EncodeChar c).map UInt8.toNat ++ bytesL cs := by
  unfold bytesL
  rw [String.toByteArray_ofList, String.toByteArray_ofList, List.utf8Encode_cons,
    List.utf8Encode_singleton]
  simp only [ByteArray.data_append, Array.toList_append, List.map_append]
  simp

theorem ascii_bytes (xs : List Char) (h : (enc xs).all (fun x => decide (x < 0x80)) = true) :
    enc xs = bytesL xs := by
  induction xs with
  | nil => simp [enc, bytesL_nil]
  | cons c cs ih =>
    rw [enc_cons] at h ⊢
    rw [bytesL_cons]
    have hc : c.val.toNat < 0x80 := by
      simp only [List.all_append, Bool.and_eq_true] at h
      have h0 := h.1
      by_cases hb : c.val.toNat < 0x10000
      · simp only [encCP, hb, if_true, List.all_cons, List.all_nil, Bool.and_true,
          decide_eq_true_eq] at h0
        exact h0
      · simp only [encCP, hb, if_false, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, decide_eq_true_eq] at h0
        omega
    have h1 : c.val ≤ 0x7f := by
      have : c.val.toNat ≤ 0x7f := by omega
      exact UInt32.le_iff_toNat_le.mpr (by simpa using this)
    simp only [encCP, show c.val.toNat < 0x10000 by omega, if_true, String.utf8EncodeChar_eq_singleton (Char.utf8Size_eq_one_iff.2 h1)]
    simp only [List.all_append, Bool.and_eq_true] at h
    have := ih h.2
    rw [this]
    have e : c.val.toUInt8.toNat = c.val.toNat := by
      rw [UInt32.toNat_toUInt8]; omega
    simp
    exact e.symm

theorem bytesOf_enc (xs : List Char) : bytesOf (enc xs) = bytesL xs := by
  unfold bytesOf utf8Of
  by_cases h : (enc xs).all (fun x => decide (x < 0x80)) = true
  · simp only [h, if_true]
    exact ascii_bytes xs h
  · simp only [h, if_false]
    exact utf8Encode_enc xs

/- source: runtime/ts/runtime.ts
export function strUtf8Size(s: string): bigint {
  const u = utf8Of(s);
  return BigInt(u === null ? s.length : u.length);
}
-/
def strUtf8Size (A : Units) : Nat :=
  match utf8Of A with
  | none => A.length
  | some u => u.length

theorem strUtf8Size_eq (A : Units) : strUtf8Size A = (bytesOf A).length := by
  unfold strUtf8Size bytesOf
  cases utf8Of A <;> rfl

/-- `strUtf8Size` is `String.utf8ByteSize`. -/
theorem strUtf8Size_correct (xs : List Char) :
    strUtf8Size (enc xs) = (String.ofList xs).utf8ByteSize := by
  rw [strUtf8Size_eq, bytesOf_enc]
  unfold bytesL
  rw [List.length_map, ← String.size_toByteArray]
  rfl

end Correctness.Runtime.TSString
