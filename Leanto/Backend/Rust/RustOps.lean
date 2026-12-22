import Leanto.Backend.Go.GoOps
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
  | .jsonTokens, [.str a] => some (jlist ((Json.tokens a).map .str))
  | .jsonQuote, [.str a] => some (.str (Leanto.EncodeJson.str a))
  | .natRepr, [.rnat a] => some (.str (Nat.repr a.val))
  | .charOfNat, [.rnat a] => some (.num ((charOfNat a).toNat))
  | .arrEmpty _, [] => some (.arr [])
  | .arrSize, [.arr xs] => some (.rnat (natOf xs.length))
  | .arrGet, [.arr xs, .rnat i] => xs[i.val]?
  | .arrSet, [.arr xs, .rnat i, x] => some (.arr (xs.set i.val x))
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

theorem bin_u {o : Op} {w v1 v2 j1 j2 v} {f : Nat → Nat → Nat} (_hw : width w = true)
    (h1 : Rep D (.u w) v1 j1) (h2 : Rep D (.u w) v2 j2) (hr : o.run [v1, v2] = some v)
    (hf : ∀ a b, a < 2 ^ w → b < 2 ^ w → f a b < 2 ^ w)
    (run : ∀ a b, o.run [.nat a, .nat b] = some (.nat (f a b)))
    (n : ∀ a b, a < 2 ^ w → b < 2 ^ w → rsop o [.num a, .num b] = some (.num (f a b))) :
    ∃ r, rsop o [j1, j2] = some r ∧ Rep D (.u w) v r := by
  obtain ⟨x, rfl, hx, rfl⟩ := rep_u h1
  obtain ⟨y, rfl, hy, rfl⟩ := rep_u h2
  rw [run] at hr; cases hr
  exact ⟨_, n _ _ hx hy, .u (hf _ _ hx hy)⟩

theorem op_ok {o ts τ vs js v} (h : opTy D o ts = some τ) (hr : RepL D ts vs js) (hv : o.run vs = some v) :
    ∃ w, rsop o js = some w ∧ Rep D τ v w := by
  unfold opTy at h
  split at h
  -- two naturals
  iterate 8
    · cases h
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      obtain ⟨a, rfl, rfl⟩ := rep_nat h1
      obtain ⟨b, rfl, rfl⟩ := rep_nat h2
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      refine ⟨_, rfl, ?_⟩
      first
        | (rw [natBin natAdd_spec]; exact .nat)
        | (rw [natBin natSub_spec]; exact .nat)
        | (rw [natBin natMul_spec]; exact .nat)
        | (rw [natBin natDiv_spec]; exact .nat)
        | (rw [natBin natRem_spec]; exact .nat)
        | (rw [natLt_eq]; exact rep_bool _)
        | (rw [natLe_eq]; exact rep_bool _)
        | (rw [natEq_eq]; exact rep_bool _)
  iterate 8
    · cases h
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      obtain ⟨a, rfl, rfl⟩ := rep_int h1
      obtain ⟨b, rfl, rfl⟩ := rep_int h2
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      refine ⟨_, rfl, ?_⟩
      first
        | (rw [intBin intAdd_spec]; exact .int)
        | (rw [intBin intSub_spec]; exact .int)
        | (rw [intBin intMul_spec]; exact .int)
        | (rw [intBin intDiv_spec]; exact .int)
        | (rw [intBin intRem_spec]; exact .int)
        | (rw [intLt_eq]; exact rep_bool _)
        | (rw [intLe_eq]; exact rep_bool _)
        | (rw [intEq_eq]; exact rep_bool _)
  · -- intOfNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_nat h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    have := Z.ofNat_spec (natOf_spec a).1
    rw [(natOf_spec a).2] at this
    exact ⟨_, rfl, by rw [int_uniq this]; exact .int⟩
  · -- intToNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_int h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, rfl, by
      have := Z.toNat_spec (intOf_spec a).1
      rw [(intOf_spec a).2] at this
      rw [nat_uniq this]; exact .nat⟩
  · -- uOfNat
    split at h
    · cases h
      obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
      obtain ⟨a, rfl, rfl⟩ := rep_nat h1
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      rename_i w hw
      refine ⟨_, rfl, ?_⟩
      rw [low_mod (width_le hw).2]; exact .u (Nat.mod_lt a (Nat.two_pow_pos w))
    · cases h
  · -- uToNat
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl⟩ := hw
      obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
      obtain ⟨a, rfl, ha, rfl⟩ := rep_u h1
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      have ha : a < 2 ^ 64 := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (width_le hw).2)
      exact ⟨_, (ite_eq_left ha).trans (by rw [small_nat ha]; rfl), .nat⟩
    · cases h
  · -- uAdd
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl, rfl⟩ := hw
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      exact bin_u (f := fun a b => (a + b) % 2 ^ _) hw h1 h2 hv (fun _ _ _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))
        (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    · cases h
  · -- uSub
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl, rfl⟩ := hw
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      exact bin_u (f := fun a b => (2 ^ _ - b + a) % 2 ^ _) hw h1 h2 hv (fun _ _ _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))
        (fun _ _ => rfl) (fun _ _ _ hb => by simp only [rsop, sub_mod hb, Int.toNat_natCast])
    · cases h
  · -- uMul
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl, rfl⟩ := hw
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      exact bin_u (f := fun a b => a * b % 2 ^ _) hw h1 h2 hv (fun _ _ _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))
        (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    · cases h
  · -- uXor
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl, rfl⟩ := hw
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      exact bin_u (f := fun a b => a ^^^ b) hw h1 h2 hv (fun _ _ => Nat.xor_lt_two_pow)
        (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    · cases h
  · -- uShr
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl, rfl⟩ := hw
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      exact bin_u (f := fun a b => a >>> (b % _)) hw h1 h2 hv (fun _ _ h _ => shr_lt _ h)
        (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    · cases h
  iterate 3
    · cases h
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      obtain ⟨a, rfl, rfl⟩ := rep_str h1
      obtain ⟨b, rfl, rfl⟩ := rep_str h2
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      refine ⟨_, rfl, ?_⟩
      first
        | exact .str
        | exact rep_bool _
        | (rw [Go.runeLt_eq, show decide (a.toList < b.toList) = decide (a < b) from
             decide_eq_decide.mpr String.lt_iff.symm]; exact rep_bool _)
  · -- strChars
    obtain ⟨l, rfl, hl⟩ := list_of h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_str h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    refine ⟨_, rfl, ?_⟩
    rw [enc_chars]
    exact list_rep hl (chars_rep _)
  · -- strOfChars
    split at h
    · rename_i hl; cases h
      obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
      simp only [Op.run, Option.map_eq_some_iff] at hv
      obtain ⟨cs, hc, rfl⟩ := hv
      obtain ⟨ns, hn, rfl⟩ := chars_list hc
      obtain ⟨js, hj, hr⟩ := rep_list (list_def hl) hn h1
      have := nums_rep hr
      refine ⟨.str (String.ofList (ns.map Char.ofNat)), ?_, .str⟩
      simp only [rsop, hj, this.1, Option.bind_eq_bind, Option.bind_some, this.2, ite_true]
    · cases h
  · -- jsonTokens
    obtain ⟨l, rfl, hl⟩ := list_of h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_str h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    refine ⟨_, rfl, ?_⟩
    rw [enc_strs]
    exact list_rep hl (strs_rep _)
  · -- jsonQuote
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_str h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, rfl, .str⟩
  · -- natRepr
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_nat h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, rfl, by rw [(natOf_spec a).2]; exact .str⟩
  · -- charToNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl, hc⟩ := rep_char h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    have ha : a < 2 ^ 64 := by unfold Nat.isValidChar at hc; omega
    exact ⟨_, (ite_eq_left ha).trans (by rw [small_nat ha]; rfl), .nat⟩
  · -- charOfNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_nat h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    refine ⟨_, rfl, ?_⟩
    rw [← ofNat_eq]; exact .char (valid_char _)
  · -- arrEmpty
    cases h; obtain ⟨rfl, rfl⟩ := repL0 hr
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, rfl, .arr .nil⟩
  · -- arrSize
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨xs, ys, rfl, rfl, h2⟩ := rep_arr h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    refine ⟨_, rfl, ?_⟩
    rw [← h2.length.2]; exact Rep.nat (n := xs.length)
  · -- arrGet
    cases h
    obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
    obtain ⟨xs, ys, rfl, rfl, h3⟩ := rep_arr h1
    obtain ⟨i, rfl, rfl⟩ := rep_nat h2
    simp only [Op.run] at hv
    have hi := (List.getElem?_eq_some_iff.mp hv).1
    obtain ⟨v', j, a, b, c⟩ := h3.get (i := i) (t := τ) (by simp [hi])
    rw [hv] at a; cases a
    exact ⟨j, by show ys[(natOf i).val]? = _; rw [(natOf_spec i).2]; exact b, c⟩
  · -- arrSet
    split at h
    · cases h; subst_vars
      obtain ⟨_, _, _, _, _, _, rfl, rfl, h1, h2, h3⟩ := repL3 hr
      obtain ⟨xs, ys, rfl, rfl, h4⟩ := rep_arr h1
      obtain ⟨i, rfl, rfl⟩ := rep_nat h2
      simp only [Op.run] at hv
      split at hv
      · cases hv; exact ⟨_, rfl, .arr (by simpa only [(natOf_spec i).2] using replicate_set h4 h3 i)⟩
      · cases hv
    · cases h
  · -- arrPush
    split at h
    · cases h; subst_vars
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      obtain ⟨xs, ys, rfl, rfl, h3⟩ := rep_arr h1
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      exact ⟨_, rfl, .arr (replicate_push h3 h2)⟩
    · cases h
  · -- arrOfList
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    simp only [Op.run, Option.map_eq_some_iff] at hv
    obtain ⟨xs, hx, rfl⟩ := hv
    obtain ⟨js, hj, hr⟩ := rep_list (list_def ht) hx h1
    exact ⟨_, by simp [rsop, hj], .arr hr⟩
  · -- arrToList
    obtain ⟨l, rfl, hl⟩ := list_of h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨xs, ys, rfl, rfl, h2⟩ := rep_arr h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, rfl, list_rep hl h2⟩
  · -- arrAppend
    split at h
    · cases h; subst_vars
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      obtain ⟨xs, js, rfl, rfl, h3⟩ := rep_arr h1
      obtain ⟨ys, ks, rfl, rfl, h4⟩ := rep_arr h2
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      exact ⟨_, rfl, .arr (replicate_append h3 h4)⟩
    · cases h
  · -- arrSlice
    cases h
    obtain ⟨_, _, _, _, _, _, rfl, rfl, h1, h2, h3⟩ := repL3 hr
    obtain ⟨xs, js, rfl, rfl, h4⟩ := rep_arr h1
    obtain ⟨a, rfl, rfl⟩ := rep_nat h2
    obtain ⟨b, rfl, rfl⟩ := rep_nat h3
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, rfl, .arr (by simpa only [(natOf_spec _).2] using replicate_take (replicate_drop h4 a) (b - a))⟩
  · -- listRevAppend
    split at h
    · rename_i hl; cases h; obtain ⟨rfl, hl⟩ := hl
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hl
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      simp only [Op.run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hv
      obtain ⟨xs, hx, ys, hy, rfl⟩ := hv
      obtain ⟨js, hj, h3⟩ := rep_list (list_def ht) hx h1
      obtain ⟨ks, hk, h4⟩ := rep_list (list_def ht) hy h2
      exact ⟨_, by simp only [rsop, hj, hk, Option.bind_eq_bind, Option.bind_some], list_rep (list_def ht) (replicate_append (replicate_reverse h3) h4)⟩
    · cases h
  · cases h


theorem rustOK : @LangOK rustLang _ where
  nat_null _ := rfl
  int_null _ := rfl
  u_null _ _ := rfl
  op_ok := op_ok
  charToNat {v w} h := by
    change rsop _ _ = _ at h
    cases v <;> simp [rsop] at h
    exact ⟨_, rfl, by rw [← h.2, small_nat h.1]; rfl⟩
  uToNat {k v w} _ h := by
    change rsop _ _ = _ at h
    cases v <;> simp [rsop] at h
    exact ⟨_, rfl, by rw [← h.2, small_nat h.1]; rfl⟩
  cmp {o c m n w} hc h := by
    change rsop _ [.rnat _, .rnat _] = _ at h
    cases o <;> simp only [cmpOf, Option.some.injEq, reduceCtorEq] at hc <;> subst hc <;>
      (simp only [rsop, natLt_eq, natLe_eq, natEq_eq, Option.some.injEq] at h; rw [← h]; rfl)
  charOfNat {n w} hv h := by
    change rsop _ [.rnat _] = _ at h
    simp only [rsop, Option.some.injEq] at h
    rw [← h, ← ofNat_eq]; exact congrArg J.num (Correctness.Runtime.TSString.ofNat_val_valid _ hv)

end
end Leanto.Backend.Rust
