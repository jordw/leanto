import Correctness.EndToEnd.RubyStrings
import Correctness.EndToEnd.JavaSInt

/-!
# Ruby links: signed fixed-width primitives (`sint64_add`, `sub`, `mul`, `div`, `mod`,
`neg`, `eq`, `lt`, `le`, `of_nat`, `to_sint8/16/32`; `sint8/16/32_to_sint64`, `_eq`)

A value of `IntN` is an `Integer` in `IntN`'s range (RubyModels.lean); the backend wraps
an operation's exact result to the width (`sWrap`, quoted in
Correctness/Runtime/Ruby.lean: `(((e) + 2^(w-1)) & (2^w - 1)) - 2^(w-1)`,
`backendWrapRb w e`). The IR evaluator computes in Lean's `IntN` (`sops`), whose
`ofInt` is that wrap (`intN_ofInt_wrap`), and `Rt.sint_div`/`Rt.sint_mod` are proved
equal to `IntN.div`/`mod` there (`rb_sint_div_wrap_int64`, `rb_sint_mod_eq_int64`).
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval
open Correctness.Runtime.Ruby

/- source: Leanto/Backend/Ruby.lean
    if name'.startsWith "to_sint" then
      -- `sint<s>_to_sint<t>`: truncate to the target width `t` (in the name)
      let toBits := (name'.drop 7).toNat!
      let th2 := 2 ^ (toBits - 1)
      mk [.s "((", .a 0 1, .s s!" + {th2}) & {mask toBits}) - {th2}"] 12
-/
/-- `sint<s>_to_sint<t>`'s template, `((a + 2^(t-1)) & (2^t - 1)) - 2^(t-1)`: the wrap
to `t` bits (`HostRbBitAnd`, the masked `&`). -/
def rbToSint (t : Nat) (a : Int) : Int := backendWrapRb t a

theorem int8_ofInt_wrap (z : Int) : (Int8.ofInt z).toInt = backendWrapRb 8 z := by
  rw [Int8.toInt_ofInt, show (8:Nat) = 7 + 1 from rfl, wrap_val, show Int8.size = 256 from rfl]
  unfold Int.bmod
  simp only [Int.reducePow]
  split <;> omega

theorem int16_ofInt_wrap (z : Int) : (Int16.ofInt z).toInt = backendWrapRb 16 z := by
  rw [Int16.toInt_ofInt, show (16:Nat) = 15 + 1 from rfl, wrap_val, show Int16.size = 65536 from rfl]
  unfold Int.bmod
  simp only [Int.reducePow]
  split <;> omega

theorem int32_ofInt_wrap (z : Int) : (Int32.ofInt z).toInt = backendWrapRb 32 z := by
  rw [Int32.toInt_ofInt, show (32:Nat) = 31 + 1 from rfl, wrap_val,
    show Int32.size = 4294967296 from rfl]
  unfold Int.bmod
  simp only [Int.reducePow]
  split <;> omega

theorem int64_ofInt_wrap (z : Int) : (Int64.ofInt z).toInt = backendWrapRb 64 z := by
  rw [Int64.toInt_ofInt, show (64:Nat) = 63 + 1 from rfl, wrap_val,
    show Int64.size = 18446744073709551616 from rfl]
  unfold Int.bmod
  simp only [Int.reducePow]
  split <;> omega

/-! ## The links -/

/-- A binary `Int64` primitive is the template `f` on the `Integer`s. -/
def RSBin (op : String) (f : Int → Int → Int) : Prop :=
  ∀ (a b : Int), JLong a → JLong b → ∀ v, RRan (.sint 64 op) [.sint 64 a, .sint 64 b] v → v = .sint 64 (f a b)

/-- A signed comparison at width `w` is the operator `f` on the `Integer`s. -/
def RSRel (w : Nat) (op : String) (f : Int → Int → Bool) : Prop :=
  ∀ (a b : Int), JLong a → JLong b → ∀ v, RRan (.sint w op) [.sint w a, .sint w b] v → v = .bool (f a b)

def RSNeg : Prop :=
  ∀ (a : Int), JLong a → ∀ v, RRan (.sint 64 "neg") [.sint 64 a] v → v = .sint 64 (backendWrapRb 64 (rbNeg a))

def RSOfNat : Prop :=
  ∀ (n : Nat) v, RRan (.sint 64 "of_nat") [.nat n] v → v = .sint 64 (backendWrapRb 64 n)

/-- `sint<s>_to_sint<t>` is the template on the `Integer`. -/
def RSTo (s t : Nat) : Prop :=
  ∀ (a : Int) v, RRan (.sint s s!"to_sint{t}") [.sint s a] v → v = .sint t (rbToSint t a)

theorem rlink_sint64_add : RSBin "add" fun x y => backendWrapRb 64 (rbAdd x y) := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, sops] at h
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  simp only [sintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  show Val.sint 64 ((Int64.ofInt a + Int64.ofInt b).toInt) = _
  rw [← Int64.ofInt_add, int64_ofInt_wrap]; rfl

theorem rlink_sint64_sub : RSBin "sub" fun x y => backendWrapRb 64 (rbSub x y) := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, sops] at h
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  simp only [sintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  show Val.sint 64 ((Int64.ofInt a - Int64.ofInt b).toInt) = _
  rw [← Int64.ofInt_sub, int64_ofInt_wrap]; rfl

theorem rlink_sint64_mul : RSBin "mul" fun x y => backendWrapRb 64 (rbMul x y) := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, sops] at h
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  simp only [sintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  show Val.sint 64 ((Int64.ofInt a * Int64.ofInt b).toInt) = _
  rw [← Int64.ofInt_mul, int64_ofInt_wrap]; rfl

theorem rlink_sint64_div : RSBin "div" fun x y => backendWrapRb 64 (rb_sint_div x y) := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, sops] at h
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  simp only [sintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  show Val.sint 64 ((Int64.div (Int64.ofInt a) (Int64.ofInt b)).toInt) = _
  rw [← rb_sint_div_wrap_int64, ofInt64 ha, ofInt64 hb]

theorem rlink_sint64_mod : RSBin "mod" fun x y => backendWrapRb 64 (rb_sint_mod x y) := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, sops] at h
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  simp only [sintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  show Val.sint 64 ((Int64.mod (Int64.ofInt a) (Int64.ofInt b)).toInt) = _
  have hm := rb_sint_mod_eq_int64 (Int64.ofInt a) (Int64.ofInt b)
  rw [ofInt64 ha, ofInt64 hb] at hm
  show Val.sint 64 _ = Val.sint 64 (backendWrapRb 64 (rb_sint_mod a b))
  rw [hm, ← int64_ofInt_wrap, Int64.ofInt_toInt]

theorem rlink_sint64_eq : RSRel 64 "eq" rbEq := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, sops] at h
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  simp only [sintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rfl

theorem rlink_sint64_lt : RSRel 64 "lt" rbLt := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, sops] at h
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  simp only [sintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  show Val.bool (decide (Int64.ofInt a < Int64.ofInt b)) = _
  rw [rbLt, decide_eq_decide.mpr (by rw [Int64.lt_iff_toInt_lt, ofInt64 ha, ofInt64 hb])]

theorem rlink_sint64_le : RSRel 64 "le" rbLe := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, sops] at h
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  simp only [sintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  show Val.bool (decide (Int64.ofInt a ≤ Int64.ofInt b)) = _
  rw [rbLe, decide_eq_decide.mpr (by rw [Int64.le_iff_toInt_le, ofInt64 ha, ofInt64 hb])]

theorem rlink_sint64_neg : RSNeg := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, sops, sintOf] at h
  rw [(runM_pure_ok' h).1]
  show Val.sint 64 ((-Int64.ofInt a).toInt) = _
  rw [← Int64.ofInt_neg, int64_ofInt_wrap]; rfl

theorem rlink_sint64_of_nat : RSOfNat := by
  rintro n v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, sops, natOf, pure_bind] at h
  rw [(runM_pure_ok' h).1]
  show Val.sint 64 ((Int64.ofInt (n : Int)).toInt) = _
  rw [int64_ofInt_wrap]

theorem wrapSigned_eq {t : Nat} (ht : t = 8 ∨ t = 16 ∨ t = 32 ∨ t = 64) (a : Int) :
    wrapSigned t a = some (backendWrapRb t a) := by
  rcases ht with rfl | rfl | rfl | rfl <;> simp only [wrapSigned, sops, Option.map_some] <;>
    congr 1
  · exact int8_ofInt_wrap a
  · exact int16_ofInt_wrap a
  · exact int32_ofInt_wrap a
  · exact int64_ofInt_wrap a

theorem rlink_sint_to {s t : Nat} (hs : s = 8 ∨ s = 16 ∨ s = 32 ∨ s = 64)
    (ht : t = 8 ∨ t = 16 ∨ t = 32 ∨ t = 64) : RSTo s t := by
  rintro a v ⟨ap, p, st, st', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have hops : ∃ o, sops s = some o := by rcases hs with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨o, ho⟩ := hops
  unfold evalPrimArms at h; dsimp only at h
  rcases ht with rfl | rfl | rfl | rfl <;>
    simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, ho, sintOf,
      evalPrimArms.sintTo, wrapSigned_eq (by decide : (8:Nat) = 8 ∨ _), wrapSigned_eq (by decide : (16:Nat) = 8 ∨ (16:Nat) = 16 ∨ _),
      wrapSigned_eq (by decide : (32:Nat) = 8 ∨ (32:Nat) = 16 ∨ (32:Nat) = 32 ∨ _),
      wrapSigned_eq (by decide : (64:Nat) = 8 ∨ (64:Nat) = 16 ∨ (64:Nat) = 32 ∨ (64:Nat) = 64)] at h <;>
    exact (runM_pure_ok' h).1

theorem rlink_sint_eq {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) : RSRel w "eq" rbEq := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have hops : ∃ o, sops w = some o := by rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨o, ho⟩ := hops
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, ho] at h
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  simp only [sintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rfl

end Correctness.EndToEnd
