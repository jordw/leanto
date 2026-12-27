import Leanto.Backend.Go.GoOps
import Leanto.Backend.Rust.RustList
import Leanto.Backend.Rust.RustStd
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# Rust: how it holds numbers, and its operations

`rsop` is trusted to be what `Leanto/Backend/Rust/RustPrint.lean` writes for each operation. A Nat or an Int is the
runtime's own `Nat` or `Int`, a machine number until it is too big for one; their operators are
transcribed line by line in `Leanto/Backend/Rust/Rust.lean`. Every value is held in one way, so that
Rust's `==` compares them. Rust compares strings by their UTF-8 bytes, which is the order of their
characters. `rustOK`: each operation gives what the core's gives.
-/
namespace Leanto.Backend.Rust
open Leanto.Verification Leanto.Core Correctness.Runtime.Rust
open Correctness.Runtime.RustStd (charOfNat charOfNat_correct)

/-! ## The operations -/

def natOf (n : Nat) : N := N.ofBig n
def intOf (i : Int) : Z := Z.ofBig i

def rsop : Op → List J → Option J
  | .natAdd, [.rnat a, .rnat b] => some (.rnat (natAdd a b))
  | .natSub, [.rnat a, .rnat b] => some (.rnat (natSub a b))
  | .natMul, [.rnat a, .rnat b] => some (.rnat (natMul a b))
  | .natDiv, [.rnat a, .rnat b] => some (.rnat (natDiv a b))
  | .natMod, [.rnat a, .rnat b] => some (.rnat (natRem a b))
  | .natLt, [.rnat a, .rnat b] => some (.bool (natCmp a b == .lt))
  | .natLe, [.rnat a, .rnat b] => some (.bool (natCmp a b != .gt))
  | .natEq, [.rnat a, .rnat b] => some (.bool (decide (a = b)))
  | .intAdd, [.rint a, .rint b] => some (.rint (intAdd a b))
  | .intSub, [.rint a, .rint b] => some (.rint (intSub a b))
  | .intMul, [.rint a, .rint b] => some (.rint (intMul a b))
  | .intDiv, [.rint a, .rint b] => some (.rint (intDiv a b))
  | .intMod, [.rint a, .rint b] => some (.rint (intRem a b))
  | .intLt, [.rint a, .rint b] => some (.bool (intCmp a b == .lt))
  | .intLe, [.rint a, .rint b] => some (.bool (intCmp a b != .gt))
  | .intEq, [.rint a, .rint b] => some (.bool (decide (a = b)))
  | .intOfNat, [.rnat a] => some (.rint (Z.ofNat a))
  | .intToNat, [.rint a] => some (.rnat (Z.toNat a))
  -- `a.to_u8_wrapping()`
  | .uOfNat w, [.rnat a] => some (.num (a.toU64Wrapping % 2 ^ w))
  -- `Nat::from(a as u64)`: a machine number is below 2^64
  | .uToNat _, [.num a] | .charToNat, [.num a] => if a < 2 ^ 64 then some (.rnat (.small a)) else none
  -- `wrapping_add`, `wrapping_sub`, `wrapping_mul`
  | .uAdd w, [.num a, .num b] => some (.num ((a + b) % 2 ^ w))
  | .uSub w, [.num a, .num b] => some (.num (((a : Int) - b) % 2 ^ w).toNat)
  | .uMul w, [.num a, .num b] => some (.num (a * b % 2 ^ w))
  | .uXor _, [.num a, .num b] => some (.num (a ^^^ b))
  -- `a >> (b & (w - 1))`
  | .uShr w, [.num a, .num b] => some (.num (a >>> (b % w)))
  | .strEq, [.str a, .str b] => some (.bool (decide (a = b)))
  | .strLt, [.str a, .str b] => some (.bool (Go.runeLt a.toList b.toList))
  | .strAppend, [.str a, .str b] => some (.str (a ++ b))
  -- its `char`s
  | .strChars, [.str a] => some (jlist (a.toList.map fun c => .num c.toNat))
  | .strOfChars, [l] => do
    let ns ← J.nums? (← l.list?)
    if ns.all fun n => decide n.isValidChar then some (.str (String.ofList (ns.map Char.ofNat))) else none
  -- the two that are defined by what they return: tested, not derived
  | .natRepr, [.rnat a] => some (.str (Nat.repr a.val))
  | .charOfNat, [.rnat a] => some (.num ((charOfNat a).toNat))
  | .arrEmpty _, [] => some (.arr [])
  | .arrSize, [.arr xs] => some (.rnat (natOf xs.length))
  | .arrGet, [.arr xs, .rnat i] => xs[i.val]?
  | .arrSet, [.arr xs, .rnat i, x] => if i.val < xs.length then some (.arr (xs.set i.val x)) else none
  | .arrPush, [.arr xs, x] => some (.arr (xs ++ [x]))
  | .arrOfList, [l] => l.list?.map .arr
  | .arrToList, [.arr xs] => some (jlist xs)
  | .arrAppend, [.arr xs, .arr ys] => some (.arr (xs ++ ys))
  | .listRevAppend, [l, k] => do some (jlist ((← l.list?).reverse ++ (← k.list?)))
  -- rt::slice: each end is brought within the slice first
  | .arrSlice, [.arr xs, .rnat a, .rnat b] => some (.arr ((xs.drop a.val).take (b.val - a.val)))
  | _, _ => none

@[reducible] def rustLang : Lang where
  nat n := .rnat (natOf n)
  int i := .rint (intOf i)
  u _ n := .num n
  op := rsop

/-! ## One way to hold a value -/

theorem natOf_spec (n : Nat) : (natOf n).Ok ∧ (natOf n).val = n := N.ofBig_spec n
theorem intOf_spec (i : Int) : (intOf i).Ok ∧ (intOf i).val = i := Z.ofBig_spec i
theorem nat_uniq {g : N} {n : Nat} (h : g.Ok ∧ g.val = n) : g = natOf n := by
  have := (natEq_spec h.1 (natOf_spec n).1)
  rw [decide_eq_decide, (natOf_spec n).2] at this; exact this.mpr h.2
theorem int_uniq {g : Z} {i : Int} (h : g.Ok ∧ g.val = i) : g = intOf i := by
  have := (intEq_spec h.1 (intOf_spec i).1)
  rw [decide_eq_decide, (intOf_spec i).2] at this; exact this.mpr h.2

theorem natBin {f : N → N → N} {g : Nat → Nat → Nat}
    (h : ∀ {a b : N}, a.Ok → b.Ok → (f a b).Ok ∧ (f a b).val = g a.val b.val) (a b : Nat) :
    f (natOf a) (natOf b) = natOf (g a b) := by
  have := h (natOf_spec a).1 (natOf_spec b).1
  rw [(natOf_spec a).2, (natOf_spec b).2] at this; exact nat_uniq this
theorem intBin {f : Z → Z → Z} {g : Int → Int → Int}
    (h : ∀ {a b : Z}, a.Ok → b.Ok → (f a b).Ok ∧ (f a b).val = g a.val b.val) (a b : Int) :
    f (intOf a) (intOf b) = intOf (g a b) := by
  have := h (intOf_spec a).1 (intOf_spec b).1
  rw [(intOf_spec a).2, (intOf_spec b).2] at this; exact int_uniq this

theorem natLt_eq (a b : Nat) : (natCmp (natOf a) (natOf b) == .lt) = decide (a < b) := by
  rw [natCmp_spec (natOf_spec a).1 (natOf_spec b).1, (natOf_spec a).2, (natOf_spec b).2, Bool.eq_iff_iff]
  simp [Nat.compare_eq_lt]
theorem natLe_eq (a b : Nat) : (natCmp (natOf a) (natOf b) != .gt) = decide (a ≤ b) := by
  rw [natCmp_spec (natOf_spec a).1 (natOf_spec b).1, (natOf_spec a).2, (natOf_spec b).2, Bool.eq_iff_iff]
  simp [Nat.compare_eq_gt]
theorem natEq_eq (a b : Nat) : decide (natOf a = natOf b) = decide (a = b) := by
  rw [natEq_spec (natOf_spec a).1 (natOf_spec b).1, (natOf_spec a).2, (natOf_spec b).2]
theorem intLt_eq (a b : Int) : (intCmp (intOf a) (intOf b) == .lt) = decide (a < b) := by
  rw [intCmp_spec, (intOf_spec a).2, (intOf_spec b).2, Bool.eq_iff_iff]
  simp [Int.compare_eq_lt]
theorem intLe_eq (a b : Int) : (intCmp (intOf a) (intOf b) != .gt) = decide (a ≤ b) := by
  rw [intCmp_spec, (intOf_spec a).2, (intOf_spec b).2, Bool.eq_iff_iff]
  simp [Int.compare_eq_gt]
theorem intEq_eq (a b : Int) : decide (intOf a = intOf b) = decide (a = b) := by
  rw [intEq_spec (intOf_spec a).1 (intOf_spec b).1, (intOf_spec a).2, (intOf_spec b).2]

theorem small_nat {n : Nat} (h : n < 2 ^ 64) : N.small n = natOf n := nat_uniq ⟨h, rfl⟩
theorem low_mod {w n : Nat} (hw : w ≤ 64) : (natOf n).toU64Wrapping % 2 ^ w = n % 2 ^ w := by
  rw [N.toU64Wrapping_spec (natOf_spec n).1, (natOf_spec n).2]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)
theorem ofNat_eq (a : Nat) : (Char.ofNat a).toNat = (charOfNat (natOf a)).toNat := by
  rw [charOfNat_correct (natOf_spec a).1, (natOf_spec a).2]

/-! ## Each operation's Rust gives what the operation gives -/

open Leanto.Verification.ToJS
section
attribute [local instance] rustLang
variable [JHost] {D : Types}

theorem rustOps : @LangOps rustLang where
  natAdd _ _ := congrArg (some <| J.rnat ·) (natBin natAdd_spec _ _)
  natSub _ _ := congrArg (some <| J.rnat ·) (natBin natSub_spec _ _)
  natMul _ _ := congrArg (some <| J.rnat ·) (natBin natMul_spec _ _)
  natDiv _ _ := congrArg (some <| J.rnat ·) (natBin natDiv_spec _ _)
  natMod _ _ := congrArg (some <| J.rnat ·) (natBin natRem_spec _ _)
  natLt _ _ := congrArg (some <| J.bool ·) (natLt_eq _ _)
  natLe _ _ := congrArg (some <| J.bool ·) (natLe_eq _ _)
  natEq _ _ := congrArg (some <| J.bool ·) (natEq_eq _ _)
  intAdd _ _ := congrArg (some <| J.rint ·) (intBin intAdd_spec _ _)
  intSub _ _ := congrArg (some <| J.rint ·) (intBin intSub_spec _ _)
  intMul _ _ := congrArg (some <| J.rint ·) (intBin intMul_spec _ _)
  intDiv _ _ := congrArg (some <| J.rint ·) (intBin intDiv_spec _ _)
  intMod _ _ := congrArg (some <| J.rint ·) (intBin intRem_spec _ _)
  intLt _ _ := congrArg (some <| J.bool ·) (intLt_eq _ _)
  intLe _ _ := congrArg (some <| J.bool ·) (intLe_eq _ _)
  intEq _ _ := congrArg (some <| J.bool ·) (intEq_eq _ _)
  intOfNat a := congrArg (some <| J.rint ·) (int_uniq (by have := Z.ofNat_spec (natOf_spec a).1; rwa [(natOf_spec a).2] at this))
  intToNat a := congrArg (some <| J.rnat ·) (nat_uniq (by have := Z.toNat_spec (intOf_spec a).1; rwa [(intOf_spec a).2] at this))
  uOfNat hw _ := congrArg (some <| J.num ·) (low_mod (width_le hw).2)
  uToNat hw ha := by
    have ha := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (width_le hw).2)
    exact (ite_eq_left ha).trans (congrArg (fun a => some (J.rnat a)) (small_nat ha))
  uAdd _ _ _ := rfl
  uSub _ _ hb := by simp only [Lang.op, Lang.u, rsop, sub_mod hb, Int.toNat_natCast]
  uMul _ _ _ := rfl
  uXor _ _ _ := rfl
  uShr _ _ _ := rfl
  strEq _ _ := rfl
  strLt a b := congrArg (some <| J.bool ·) ((Go.runeLt_eq _ _).trans (decide_eq_decide.mpr String.lt_iff.symm))
  strAppend _ _ := rfl
  strChars _ := rfl
  strOfChars h1 h2 h3 := by simp only [Lang.op, Lang.nat, rsop, h1, h2, h3, Option.bind_eq_bind, Option.bind_some, ite_true]
  natRepr a := by simp only [Lang.op, Lang.nat, rsop, (natOf_spec a).2]
  charToNat {a} h := by
    have ha := (show a < 2 ^ 64 by unfold Nat.isValidChar at h; omega)
    exact (ite_eq_left ha).trans (congrArg (fun a => some (J.rnat a)) (small_nat ha))
  charOfNat a := congrArg (some <| J.num ·) ((ofNat_eq a).symm)
  arrEmpty _ := rfl
  arrSize _ := rfl
  arrGet _ i := by simp only [Lang.op, Lang.nat, rsop, (natOf_spec i).2]
  arrSet {xs i} x h := (ite_eq_left (by rw [(natOf_spec i).2]; exact h)).trans (by rw [(natOf_spec i).2])
  arrPush _ _ := rfl
  arrOfList h := by simp only [Lang.op, Lang.nat, rsop, h, Option.map_some]
  arrToList _ := rfl
  arrAppend _ _ := rfl
  arrSlice _ a b := by simp only [Lang.op, Lang.nat, rsop, (natOf_spec a).2, (natOf_spec b).2]
  listRevAppend h k := by simp only [Lang.op, Lang.nat, rsop, h, k, Option.bind_eq_bind, Option.bind_some]

theorem rustOK : @LangOK rustLang _ :=
  have := rustOps
  LangOps.ok (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun {v w} h => by change rsop _ _ = _ at h; cases v <;> simp [rsop] at h; exact ⟨_, rfl, h.2.symm.trans (congrArg J.rnat (small_nat h.1))⟩)
    (fun {k v w} hk h => by change rsop _ _ = _ at h; cases v <;> simp [rsop] at h; exact ⟨_, rfl, h.2.symm.trans (congrArg J.rnat (small_nat h.1))⟩)

end
end Leanto.Backend.Rust
