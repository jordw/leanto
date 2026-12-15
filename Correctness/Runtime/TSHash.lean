import Correctness.Runtime.TSChecksShape

/-!
# `runtime/ts/runtime.ts`: `hashStr`, `hashMix`, `hashBig`

A `KeyFn`'s `hash` only has to agree with `eq` (equal keys, equal hashes), which any function of
the key's fields does; Lean's own hash order is not observable. What these theorems pin down is
what each function computes: `hashStr` is FNV-1a (32 bits) over the UTF-16 units, `hashMix` and
`hashBig` are 32-bit integer expressions whose results are always `int32` values.

Model (trusted): JS `^`, `|` and `Math.imul` on integer-valued numbers are 32-bit two's
complement (ECMA-262 `ToInt32`; `Math.imul` 21.3.2.19), `>>>` shifts the `ToUint32`; BigInt `^`
and `>>` are two's complement on all bits, of which only the low 32 reach the result.
-/

namespace Correctness.Runtime.TSString

/-- -- model: `Math.imul(a, b)` for integer-valued numbers. -/
def imul (a b : Int) : Int := (BitVec.ofInt 32 a * BitVec.ofInt 32 b).toInt

/-- -- model: `a ^ b` for integer-valued numbers (`ToInt32` of each, xor, as `int32`). -/
def xor32 (a b : Int) : Int := (BitVec.ofInt 32 a ^^^ BitVec.ofInt 32 b).toInt

/-- -- model: `a >>> n` for an integer-valued number (`ToUint32 a`, shifted right). -/
def ushr32 (a : Int) (n : Nat) : Int := ((BitVec.ofInt 32 a).ushiftRight n).toNat

/- source: runtime/ts/runtime.ts
export function hashStr(s: string): number {
  let h = 0x811c9dc5;
  for (let i = 0; i < s.length; i++) h = Math.imul(h ^ s.charCodeAt(i), 0x01000193);
  return h;
}
-/
def hashLoop : Int → Units → Int
  | h, [] => h
  | h, c :: cs => hashLoop (imul (xor32 h c) 0x01000193) cs

def hashStr (A : Units) : Int := hashLoop 0x811c9dc5 A

/-- The standard 32-bit FNV-1a: xor the unit, multiply by the FNV prime. -/
def fnv1a (A : Units) : BitVec 32 :=
  A.foldl (fun h c => (h ^^^ BitVec.ofNat 32 c) * 0x01000193#32) 0x811c9dc5#32

theorem hashLoop_fnv (A : Units) : ∀ h : Int,
    BitVec.ofInt 32 (hashLoop h A) =
      A.foldl (fun h c => (h ^^^ BitVec.ofNat 32 c) * 0x01000193#32) (BitVec.ofInt 32 h) := by
  induction A with
  | nil => intro h; rfl
  | cons c cs ih =>
    intro h
    simp only [hashLoop, List.foldl_cons]
    rw [ih]
    congr 1
    unfold imul xor32
    rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt]
    congr 2

/-- `hashStr` is FNV-1a on 32 bits (as an `int32`, except that the empty string gives the
offset basis `0x811c9dc5` itself, as an unsigned number). -/
theorem hashStr_fnv (A : Units) : BitVec.ofInt 32 (hashStr A) = fnv1a A := by
  unfold hashStr fnv1a
  rw [hashLoop_fnv]
  rfl

theorem bv_range (x : BitVec 32) : -2147483648 ≤ x.toInt ∧ x.toInt < 2147483648 := by
  have h1 := BitVec.le_toInt x
  have h2 := BitVec.toInt_lt (x := x)
  have e : (2 : Int) ^ (32 - 1) = 2147483648 := by decide
  generalize x.toInt = y at *
  rw [e] at h1 h2
  omega

theorem imul_range (a b : Int) : -2147483648 ≤ imul a b ∧ imul a b < 2147483648 := bv_range _

theorem hashLoop_range (A : Units) : ∀ h : Int, A ≠ [] → -2147483648 ≤ hashLoop h A ∧ hashLoop h A < 2147483648 := by
  induction A with
  | nil => intro h hne; exact absurd rfl hne
  | cons c cs ih =>
    intro h _
    cases cs with
    | nil =>
      show -2147483648 ≤ imul _ _ ∧ imul _ _ < 2147483648
      exact imul_range _ _
    | cons d ds =>
      have := ih (imul (xor32 h c) 0x01000193) (List.cons_ne_nil d ds)
      rw [hashLoop]
      exact this

/-- Over a non-empty string `hashStr` is an `int32`. -/
theorem hashStr_range (A : Units) (h : A ≠ []) : -2147483648 ≤ hashStr A ∧ hashStr A < 2147483648 :=
  by unfold hashStr; exact hashLoop_range A _ h

/-- -- model: `x | 0`, `ToInt32` of an integer-valued number. -/
def toInt32 (x : Int) : Int := (BitVec.ofInt 32 x).toInt

/- source: runtime/ts/runtime.ts
export function hashMix(h: number, x: number): number {
  return (Math.imul(h ^ (h >>> 15), 0x2c1b3c6d) + x) | 0;
}
-/
def hashMix (h x : Int) : Int := toInt32 (imul (xor32 h (ushr32 h 15)) 0x2c1b3c6d + x)

/-- `hashMix` is the 32-bit expression `(h ^ h >>> 15) * 0x2c1b3c6d + x`, wrapping. -/
theorem hashMix_bv (h x : Int) :
    BitVec.ofInt 32 (hashMix h x) =
      ((BitVec.ofInt 32 h ^^^ (BitVec.ofInt 32 h).ushiftRight 15) * 0x2c1b3c6d#32) + BitVec.ofInt 32 x := by
  unfold hashMix toInt32 imul xor32 ushr32
  rw [BitVec.ofInt_toInt]
  have e1 : BitVec.ofInt 32 (((BitVec.ofInt 32 h).ushiftRight 15).toNat : Int) =
      (BitVec.ofInt 32 h).ushiftRight 15 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e2 : BitVec.ofInt 32 (BitVec.ofInt 32 h ^^^ BitVec.ofInt 32 (((BitVec.ofInt 32 h).ushiftRight 15).toNat : Int)).toInt
      = BitVec.ofInt 32 h ^^^ (BitVec.ofInt 32 h).ushiftRight 15 := by
    rw [BitVec.ofInt_toInt, e1]
  rw [BitVec.ofInt_add, e2]
  congr 1
  have : BitVec.ofInt 32 739982445 = 739982445#32 := by decide
  rw [this, BitVec.ofInt_toInt]

theorem hashMix_range (h x : Int) : -2147483648 ≤ hashMix h x ∧ hashMix h x < 2147483648 := bv_range _

/- source: runtime/ts/runtime.ts
export function hashBig(v: bigint): number {
  const n = Number(v);
  return (n | 0) === n ? n : Number(BigInt.asIntN(32, v ^ (v >> 32n) ^ (v >> 64n)));
}
-/
/-- -- model: `Number(v)` is an `int32` value exactly when `v` is (rounding keeps magnitudes
above `2^53` above `2^31`, and the `int32`s are exact); BigInt `^` and `>>` are two's complement,
so the low 32 bits of `v ^ (v >> 32) ^ (v >> 64)` are the xor of the low 32 bits of `v`,
`v / 2^32` and `v / 2^64` (`>>` is floor division). -/
def hashBig (v : Int) : Int :=
  if -2147483648 ≤ v ∧ v < 2147483648 then v
  else (BitVec.ofInt 32 v ^^^ BitVec.ofInt 32 (v / 4294967296) ^^^ BitVec.ofInt 32 (v / 18446744073709551616)).toInt

/-- An `int32` key hashes to itself. -/
theorem hashBig_int32 (v : Int) (h : -2147483648 ≤ v ∧ v < 2147483648) : hashBig v = v := by
  unfold hashBig; simp [h]

theorem hashBig_range (v : Int) : -2147483648 ≤ hashBig v ∧ hashBig v < 2147483648 := by
  unfold hashBig
  split
  · assumption
  · exact bv_range _

end Correctness.Runtime.TSString
