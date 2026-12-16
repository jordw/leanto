import Correctness.EndToEnd.JavaUInt

/-!
# `UIntN`'s bitwise operations in the IR evaluator, at each width

`uops w`'s `land`, `lor`, `xor`, `shl`, `shr`, `cpl` on canonical values (below `2^w`)
are the `Nat` bit operations, the shift counted modulo the width and `shl` reduced
modulo `2^w`. The same facts as Correctness/EndToEnd/GoPrims.lean's `uops_bits`
(namespace `Correctness.EndToEnd.Go`), restated here so that Java's links do not
depend on Go's file. Only the IR side: nothing here is Java.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Correctness.EndToEnd.UInt

theorem juops8_bits : ∃ o, uops 8 = some o ∧
    (∀ a b, a < 2 ^ 8 → b < 2 ^ 8 → o.land a b = a &&& b) ∧
    (∀ a b, a < 2 ^ 8 → b < 2 ^ 8 → o.lor a b = a ||| b) ∧
    (∀ a b, a < 2 ^ 8 → b < 2 ^ 8 → o.xor a b = a ^^^ b) ∧
    (∀ a b, a < 2 ^ 8 → b < 2 ^ 8 → o.shl a b = (a <<< (b % 8)) % 2 ^ 8) ∧
    (∀ a b, a < 2 ^ 8 → b < 2 ^ 8 → o.shr a b = a >>> (b % 8)) ∧
    (∀ a, a < 2 ^ 8 → o.cpl a = 2 ^ 8 - 1 - a) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt8, x.land y = x &&& y from fun _ _ => rfl, UInt8.toNat_and,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt8, x.lor y = x ||| y from fun _ _ => rfl, UInt8.toNat_or,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt8, x.xor y = x ^^^ y from fun _ _ => rfl, UInt8.toNat_xor,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt8, x.shiftLeft y = x <<< y from fun _ _ => rfl, UInt8.toNat_shiftLeft,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt8, x.shiftRight y = x >>> y from fun _ _ => rfl, UInt8.toNat_shiftRight,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a ha
    simp only [mkUOps, show ∀ x : UInt8, x.complement = ~~~x from fun _ => rfl, UInt8.toNat_not,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha]

theorem juops16_bits : ∃ o, uops 16 = some o ∧
    (∀ a b, a < 2 ^ 16 → b < 2 ^ 16 → o.land a b = a &&& b) ∧
    (∀ a b, a < 2 ^ 16 → b < 2 ^ 16 → o.lor a b = a ||| b) ∧
    (∀ a b, a < 2 ^ 16 → b < 2 ^ 16 → o.xor a b = a ^^^ b) ∧
    (∀ a b, a < 2 ^ 16 → b < 2 ^ 16 → o.shl a b = (a <<< (b % 16)) % 2 ^ 16) ∧
    (∀ a b, a < 2 ^ 16 → b < 2 ^ 16 → o.shr a b = a >>> (b % 16)) ∧
    (∀ a, a < 2 ^ 16 → o.cpl a = 2 ^ 16 - 1 - a) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt16, x.land y = x &&& y from fun _ _ => rfl, UInt16.toNat_and,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt16, x.lor y = x ||| y from fun _ _ => rfl, UInt16.toNat_or,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt16, x.xor y = x ^^^ y from fun _ _ => rfl, UInt16.toNat_xor,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt16, x.shiftLeft y = x <<< y from fun _ _ => rfl, UInt16.toNat_shiftLeft,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt16, x.shiftRight y = x >>> y from fun _ _ => rfl, UInt16.toNat_shiftRight,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a ha
    simp only [mkUOps, show ∀ x : UInt16, x.complement = ~~~x from fun _ => rfl, UInt16.toNat_not,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt ha]

theorem juops32_bits : ∃ o, uops 32 = some o ∧
    (∀ a b, a < 2 ^ 32 → b < 2 ^ 32 → o.land a b = a &&& b) ∧
    (∀ a b, a < 2 ^ 32 → b < 2 ^ 32 → o.lor a b = a ||| b) ∧
    (∀ a b, a < 2 ^ 32 → b < 2 ^ 32 → o.xor a b = a ^^^ b) ∧
    (∀ a b, a < 2 ^ 32 → b < 2 ^ 32 → o.shl a b = (a <<< (b % 32)) % 2 ^ 32) ∧
    (∀ a b, a < 2 ^ 32 → b < 2 ^ 32 → o.shr a b = a >>> (b % 32)) ∧
    (∀ a, a < 2 ^ 32 → o.cpl a = 2 ^ 32 - 1 - a) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt32, x.land y = x &&& y from fun _ _ => rfl, UInt32.toNat_and,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt32, x.lor y = x ||| y from fun _ _ => rfl, UInt32.toNat_or,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt32, x.xor y = x ^^^ y from fun _ _ => rfl, UInt32.toNat_xor,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt32, x.shiftLeft y = x <<< y from fun _ _ => rfl, UInt32.toNat_shiftLeft,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt32, x.shiftRight y = x >>> y from fun _ _ => rfl, UInt32.toNat_shiftRight,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a ha
    simp only [mkUOps, show ∀ x : UInt32, x.complement = ~~~x from fun _ => rfl, UInt32.toNat_not,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha]

theorem juops64_bits : ∃ o, uops 64 = some o ∧
    (∀ a b, a < 2 ^ 64 → b < 2 ^ 64 → o.land a b = a &&& b) ∧
    (∀ a b, a < 2 ^ 64 → b < 2 ^ 64 → o.lor a b = a ||| b) ∧
    (∀ a b, a < 2 ^ 64 → b < 2 ^ 64 → o.xor a b = a ^^^ b) ∧
    (∀ a b, a < 2 ^ 64 → b < 2 ^ 64 → o.shl a b = (a <<< (b % 64)) % 2 ^ 64) ∧
    (∀ a b, a < 2 ^ 64 → b < 2 ^ 64 → o.shr a b = a >>> (b % 64)) ∧
    (∀ a, a < 2 ^ 64 → o.cpl a = 2 ^ 64 - 1 - a) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt64, x.land y = x &&& y from fun _ _ => rfl, UInt64.toNat_and,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt64, x.lor y = x ||| y from fun _ _ => rfl, UInt64.toNat_or,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt64, x.xor y = x ^^^ y from fun _ _ => rfl, UInt64.toNat_xor,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt64, x.shiftLeft y = x <<< y from fun _ _ => rfl, UInt64.toNat_shiftLeft,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a b ha hb
    simp only [mkUOps, show ∀ x y : UInt64, x.shiftRight y = x >>> y from fun _ _ => rfl, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro a ha
    simp only [mkUOps, show ∀ x : UInt64, x.complement = ~~~x from fun _ => rfl, UInt64.toNat_not,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha]

theorem juops_bits {w : Nat} (hw : wOk w) : ∃ o, uops w = some o ∧
    (∀ a b, a < 2 ^ w → b < 2 ^ w → o.land a b = a &&& b) ∧
    (∀ a b, a < 2 ^ w → b < 2 ^ w → o.lor a b = a ||| b) ∧
    (∀ a b, a < 2 ^ w → b < 2 ^ w → o.xor a b = a ^^^ b) ∧
    (∀ a b, a < 2 ^ w → b < 2 ^ w → o.shl a b = (a <<< (b % w)) % 2 ^ w) ∧
    (∀ a b, a < 2 ^ w → b < 2 ^ w → o.shr a b = a >>> (b % w)) ∧
    (∀ a, a < 2 ^ w → o.cpl a = 2 ^ w - 1 - a) := by
  rcases wOk_cases hw with rfl | rfl | rfl | rfl
  · exact juops8_bits
  · exact juops16_bits
  · exact juops32_bits
  · exact juops64_bits


end Correctness.EndToEnd
