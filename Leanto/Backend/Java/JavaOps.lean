import Leanto.Backend.Go.GoOps
import Leanto.Backend.Java.Java
import Leanto.Backend.Python.Python
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# Java: how it holds numbers, and its operations

`javaop` is trusted to be what `Leanto/Backend/Java/JavaPrint.lean` writes for each operation. A Nat or an Int is a
`BigInteger`, whose `add`, `subtract` and `multiply` are exact; the functions of Rt.java that divide are
transcribed in `Leanto/Backend/Java/Java.lean`. A character is an `int`. A number of fixed width is a
`long` of the same low bits: below 64 bits that is the number itself. Strings compare by their
characters. `javaOK`: each operation gives what the core's gives.
-/
namespace Leanto.Backend.Java
open Leanto.Verification Leanto.Core Correctness.Runtime.Java

/-! ## The operations -/

/-- Rt.charOfNat: not a character is the character 0. -/
def charOfNat (n : Nat) : Nat := if n < 0xD800 ∨ (0xDFFF < n ∧ n ≤ 0x10FFFF) then n else 0
theorem charOfNat_eq (n : Nat) : charOfNat n = (Char.ofNat n).toNat := Correctness.Runtime.Python.rt_char_of_nat_eq n

def javaop : Op → List J → Option J
  | .natAdd, [.big a, .big b] | .intAdd, [.big a, .big b] => some (.big (a + b))
  | .natMul, [.big a, .big b] | .intMul, [.big a, .big b] => some (.big (a * b))
  | .intSub, [.big a, .big b] => some (.big (a - b))
  | .natSub, [.big a, .big b] => some (.big (natSub a b))
  | .natDiv, [.big a, .big b] => some (.big (natDiv a b))
  | .natMod, [.big a, .big b] => some (.big (natMod a b))
  | .intDiv, [.big a, .big b] => some (.big (intDiv a b))
  | .intMod, [.big a, .big b] => some (.big (intMod a b))
  | .natLt, [.big a, .big b] | .intLt, [.big a, .big b] => some (.bool (decide (a < b)))
  | .natLe, [.big a, .big b] | .intLe, [.big a, .big b] => some (.bool (decide (a ≤ b)))
  | .natEq, [.big a, .big b] | .intEq, [.big a, .big b] => some (.bool (decide (a = b)))
  | .intOfNat, [.big a] => some (.big a)
  -- `Rt.intToNat`
  | .intToNat, [.big a] => some (.big (if a < 0 then 0 else a))
  -- `a.longValue() & 0xffL`: the low bits
  | .uOfNat w, [.big a] => some (.num (a % 2 ^ w).toNat)
  -- `BigInteger.valueOf(a)`; `Rt.ofU64(a)` when the `long` can be negative
  | .uToNat _, [.num a] | .charToNat, [.num a] => some (.big a)
  -- `(a + b) & 0xffL`: `long` arithmetic keeps the low 64 bits, and `&` those of the width
  | .uAdd w, [.num a, .num b] => some (.num ((a + b) % 2 ^ w))
  | .uSub w, [.num a, .num b] => some (.num (((a : Int) - b) % 2 ^ w).toNat)
  | .uMul w, [.num a, .num b] => some (.num (a * b % 2 ^ w))
  | .uXor _, [.num a, .num b] => some (.num (a ^^^ b))
  -- `a >>> (b & (w - 1))`
  | .uShr w, [.num a, .num b] => some (.num (a >>> (b % w)))
  | .strEq, [.str a, .str b] => some (.bool (decide (a = b)))
  | .strLt, [.str a, .str b] => some (.bool (Go.runeLt a.toList b.toList))
  | .strAppend, [.str a, .str b] => some (.str (a ++ b))
  -- the code points
  | .strChars, [.str a] => some (jlist (a.toList.map fun c => .num c.toNat))
  -- `appendCodePoint` of each; a surrogate is outside the model
  | .strOfChars, [l] => do
    let ns ← J.nums? (← l.list?)
    if ns.all fun n => decide n.isValidChar then some (.str (String.ofList (ns.map Char.ofNat))) else none
  -- the two that are defined by what they return: tested, not derived
  | .jsonTokens, [.str a] => some (jlist ((Json.tokens a).map .str))
  | .jsonQuote, [.str a] => some (.str (Leanto.EncodeJson.str a))
  | .natRepr, [.big a] => some (.str (Nat.repr a.toNat))
  | .charOfNat, [.big a] => some (.num (charOfNat a.toNat))
  | .arrEmpty _, [] => some (.arr [])
  | .arrSize, [.arr xs] => some (.big xs.length)
  | .arrGet, [.arr xs, .big i] => xs[i.toNat]?
  | .arrSet, [.arr xs, .big i, x] => some (.arr (xs.set i.toNat x))
  | .arrPush, [.arr xs, x] => some (.arr (xs ++ [x]))
  | .arrOfList, [l] => l.list?.map .arr
  | .arrToList, [.arr xs] => some (jlist xs)
  | .arrAppend, [.arr xs, .arr ys] => some (.arr (xs ++ ys))
  | .listRevAppend, [l, k] => do some (jlist ((← l.list?).reverse ++ (← k.list?)))
  | .arrSlice, [.arr xs, .big a, .big b] => some (.arr ((xs.drop a.toNat).take (b.toNat - a.toNat)))
  | _, _ => none

@[reducible] def javaLang : Lang where
  nat n := .big n
  int i := .big i
  u _ n := .num n
  op := javaop

theorem toNat_eq (a : Int) : (if a < 0 then 0 else a) = ((a.toNat : Nat) : Int) := by split <;> omega
theorem low_bits (w n : Nat) : ((n : Int) % 2 ^ w).toNat = n % 2 ^ w := by
  rw [show (2 : Int) ^ w = ((2 ^ w : Nat) : Int) by simp, ← Int.natCast_emod, Int.toNat_natCast]

/-! ## Each operation's Java gives what the operation gives -/

open Leanto.Verification.ToJS
section
attribute [local instance] javaLang
variable [JHost] {D : Types}

theorem bin_u {o : Op} {w v1 v2 j1 j2 v} {f : Nat → Nat → Nat} (_hw : width w = true)
    (h1 : Rep D (.u w) v1 j1) (h2 : Rep D (.u w) v2 j2) (hr : o.run [v1, v2] = some v)
    (hf : ∀ a b, a < 2 ^ w → b < 2 ^ w → f a b < 2 ^ w)
    (run : ∀ a b, o.run [.nat a, .nat b] = some (.nat (f a b)))
    (n : ∀ a b, a < 2 ^ w → b < 2 ^ w → javaop o [.num a, .num b] = some (.num (f a b))) :
    ∃ r, javaop o [j1, j2] = some r ∧ Rep D (.u w) v r := by
  obtain ⟨x, rfl, hx, rfl⟩ := rep_u h1
  obtain ⟨y, rfl, hy, rfl⟩ := rep_u h2
  rw [run] at hr; cases hr
  exact ⟨_, n _ _ hx hy, .u (hf _ _ hx hy)⟩

theorem op_ok {o ts τ vs js v} (h : opTy D o ts = some τ) (hr : RepL D ts vs js) (hv : o.run vs = some v) :
    ∃ w, javaop o js = some w ∧ Rep D τ v w := by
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
        | exact .nat
        | (rw [natSub_correct]; exact .nat)
        | (rw [natDiv_correct]; exact .nat)
        | (rw [natMod_correct]; exact .nat)
        | (simp only [Int.ofNat_lt, Int.ofNat_le, Int.natCast_inj]; exact rep_bool _)
  iterate 8
    · cases h
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      obtain ⟨a, rfl, rfl⟩ := rep_int h1
      obtain ⟨b, rfl, rfl⟩ := rep_int h2
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      refine ⟨_, rfl, ?_⟩
      first
        | exact .int
        | (rw [intDiv_correct]; exact .int)
        | (rw [intMod_correct]; exact .int)
        | exact rep_bool _
  · -- intOfNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_nat h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, rfl, .int⟩
  · -- intToNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_int h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, rfl, by rw [toNat_eq]; exact .nat⟩
  · -- uOfNat
    split at h
    · cases h
      obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
      obtain ⟨a, rfl, rfl⟩ := rep_nat h1
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      rename_i w hw
      refine ⟨_, rfl, ?_⟩
      rw [low_bits]; exact .u (Nat.mod_lt a (Nat.two_pow_pos w))
    · cases h
  · -- uToNat
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl⟩ := hw
      obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
      obtain ⟨a, rfl, ha, rfl⟩ := rep_u h1
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      exact ⟨_, rfl, .nat⟩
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
        (fun _ _ => rfl) (fun _ _ _ hb => by simp only [javaop, sub_mod hb, Int.toNat_natCast])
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
      simp only [javaop, hj, this.1, Option.bind_eq_bind, Option.bind_some, this.2, ite_true]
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
    exact ⟨_, rfl, .str⟩
  · -- charToNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl, hc⟩ := rep_char h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, rfl, .nat⟩
  · -- charOfNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_nat h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    refine ⟨_, rfl, ?_⟩
    rw [Int.toNat_natCast, charOfNat_eq]; exact .char (valid_char _)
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
    exact ⟨j, b, c⟩
  · -- arrSet
    split at h
    · cases h; subst_vars
      obtain ⟨_, _, _, _, _, _, rfl, rfl, h1, h2, h3⟩ := repL3 hr
      obtain ⟨xs, ys, rfl, rfl, h4⟩ := rep_arr h1
      obtain ⟨i, rfl, rfl⟩ := rep_nat h2
      simp only [Op.run] at hv
      split at hv
      · cases hv; exact ⟨_, rfl, .arr (by exact replicate_set h4 h3 i)⟩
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
    exact ⟨_, by simp [javaop, hj], .arr hr⟩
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
    exact ⟨_, rfl, .arr (replicate_take (replicate_drop h4 a) (b - a))⟩
  · -- listRevAppend
    split at h
    · rename_i hl; cases h; obtain ⟨rfl, hl⟩ := hl
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hl
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      simp only [Op.run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hv
      obtain ⟨xs, hx, ys, hy, rfl⟩ := hv
      obtain ⟨js, hj, h3⟩ := rep_list (list_def ht) hx h1
      obtain ⟨ks, hk, h4⟩ := rep_list (list_def ht) hy h2
      exact ⟨_, by simp only [javaop, hj, hk, Option.bind_eq_bind, Option.bind_some], list_rep (list_def ht) (replicate_append (replicate_reverse h3) h4)⟩
    · cases h
  · cases h


theorem javaOK : @LangOK javaLang _ where
  nat_null _ := rfl
  int_null _ := rfl
  u_null _ _ := rfl
  op_ok := op_ok
  charToNat {v w} h := by
    change javaop _ _ = _ at h
    cases v <;> simp [javaop] at h
    exact ⟨_, rfl, h.symm⟩
  uToNat {k v w} _ h := by
    change javaop _ _ = _ at h
    cases v <;> simp [javaop] at h
    exact ⟨_, rfl, h.symm⟩
  cmp {o c m n w} hc h := by
    change javaop _ [.big _, .big _] = _ at h
    cases o <;> simp only [cmpOf, Option.some.injEq, reduceCtorEq] at hc <;> subst hc <;>
      (simp [javaop] at h; rw [← h]; simp [Cmp.run] <;> omega)
  charOfNat {n w} hv h := by
    change javaop _ [.big _] = _ at h
    simp only [Nat.isValidChar] at hv
    simp only [javaop, charOfNat, Option.some.injEq] at h
    rw [← h]; congr 1; simp only [Int.toNat_natCast]; split <;> simp_all <;> omega
end
end Leanto.Backend.Java
