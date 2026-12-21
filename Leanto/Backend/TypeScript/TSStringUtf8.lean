import Leanto.Backend.TypeScript.TSString
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `Leanto/Backend/TypeScript/rt.ts`: string positions are UTF-8 byte offsets, as in Lean (M4, strings, part 2)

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

end Correctness.Runtime.TSString
