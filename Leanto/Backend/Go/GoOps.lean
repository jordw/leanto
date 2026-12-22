import Leanto.Verification.ToJSOps
import Leanto.Backend.Go.GoStd
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# Go: how it holds numbers, and its operations

`gop` is trusted to be what `Leanto/Backend/Go/GoPrint.lean` writes for each operation; the functions of
rt.go it uses are transcribed line by line in `Leanto/Backend/Go/Go.lean` and `GoStd.lean`.
Every value is held in one way, so that Go's `==` compares them. `goOK`: each operation gives what
the core's gives.
-/
namespace Leanto.Backend.Go
open Leanto.Verification Leanto.Core RuntimeGo

/-! ## The operations -/

/-- rt.StrLt: rune by rune. -/
def runeLt : List Char → List Char → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: as, b :: bs => if a.toNat ≠ b.toNat then decide (a.toNat < b.toNat) else runeLt as bs

/-- `a == b`, of two `rt.Nat` -/
def natEq (a b : GoNat) : Bool := decide (a.small = b.small) && decide (a.big = b.big)
def intEq (a b : GoInt) : Bool := decide (a.small = b.small) && decide (a.big = b.big)

def gop : Op → List J → Option J
  | .natAdd, [.gnat a, .gnat b] => some (.gnat (natAdd a b))
  | .natSub, [.gnat a, .gnat b] => some (.gnat (natSub a b))
  | .natMul, [.gnat a, .gnat b] => some (.gnat (natMul a b))
  | .natDiv, [.gnat a, .gnat b] => some (.gnat (natDiv a b))
  | .natMod, [.gnat a, .gnat b] => some (.gnat (natMod a b))
  | .natLt, [.gnat a, .gnat b] => some (.bool (decide (natCmp a b < 0)))
  | .natLe, [.gnat a, .gnat b] => some (.bool (decide (natCmp a b ≤ 0)))
  | .natEq, [.gnat a, .gnat b] => some (.bool (natEq a b))
  | .intAdd, [.gint a, .gint b] => some (.gint (intAdd a b))
  | .intSub, [.gint a, .gint b] => some (.gint (intSub a b))
  | .intMul, [.gint a, .gint b] => some (.gint (intMul a b))
  | .intDiv, [.gint a, .gint b] => some (.gint (intDiv a b))
  | .intMod, [.gint a, .gint b] => some (.gint (intMod a b))
  | .intLt, [.gint a, .gint b] => some (.bool (decide (intCmp a b < 0)))
  | .intLe, [.gint a, .gint b] => some (.bool (decide (intCmp a b ≤ 0)))
  | .intEq, [.gint a, .gint b] => some (.bool (intEq a b))
  | .intOfNat, [.gnat a] => some (.gint (natToInt a))
  | .intToNat, [.gint a] => some (.gnat (intToNat a))
  -- `uint8(a.Low64())`
  | .uOfNat w, [.gnat a] => some (.num (natLow64 a % 2 ^ w))
  -- `rt.NatOf(uint64(a))`: a machine number is below 2^64
  | .uToNat _, [.num a] | .charToNat, [.num a] => if a < 2 ^ 64 then some (.gnat ⟨a, none⟩) else none
  -- Go's unsigned arithmetic wraps
  | .uAdd w, [.num a, .num b] => some (.num ((a + b) % 2 ^ w))
  | .uSub w, [.num a, .num b] => some (.num (((a : Int) - b) % 2 ^ w).toNat)
  | .uMul w, [.num a, .num b] => some (.num (a * b % 2 ^ w))
  | .uXor _, [.num a, .num b] => some (.num (a ^^^ b))
  -- `a >> (b & (w - 1))`
  | .uShr w, [.num a, .num b] => some (.num (a >>> (b % w)))
  | .strEq, [.str a, .str b] => some (.bool (decide (a = b)))
  | .strLt, [.str a, .str b] => some (.bool (runeLt a.toList b.toList))
  | .strAppend, [.str a, .str b] => some (.str (a ++ b))
  -- a string's runes
  | .strChars, [.str a] => some (jlist (a.toList.map fun c => .num c.toNat))
  | .strOfChars, [l] => do
    let ns ← J.nums? (← l.list?)
    if ns.all fun n => decide n.isValidChar then some (.str (String.ofList (ns.map Char.ofNat))) else none
  -- the two that are defined by what they return: tested, not derived
  | .jsonTokens, [.str a] => some (jlist ((Json.tokens a).map .str))
  | .jsonQuote, [.str a] => some (.str (Leanto.EncodeJson.str a))
  | .natRepr, [.gnat a] => some (.str (goNatString a))
  | .charOfNat, [.gnat a] => some (.num (goCharOfNat a))
  | .arrEmpty _, [] => some (.arr [])
  | .arrSize, [.arr xs] => some (.gnat (natOf xs.length))
  | .arrGet, [.arr xs, .gnat i] => xs[i.val]?
  | .arrSet, [.arr xs, .gnat i, x] => some (.arr (xs.set i.val x))
  | .arrPush, [.arr xs, x] => some (.arr (xs ++ [x]))
  | .arrOfList, [l] => l.list?.map .arr
  | .arrToList, [.arr xs] => some (jlist xs)
  | .arrAppend, [.arr xs, .arr ys] => some (.arr (xs ++ ys))
  | .listRevAppend, [l, k] => do some (jlist ((← l.list?).reverse ++ (← k.list?)))
  -- rt.Slice: each end is brought within the slice first
  | .arrSlice, [.arr xs, .gnat a, .gnat b] => some (.arr ((xs.drop a.val).take (b.val - a.val)))
  | _, _ => none

@[reducible] def goLang : Lang where
  nat n := .gnat (natOf n)
  int i := .gint (intOwned i)
  u _ n := .num n
  op := gop

/-! ## One way to hold a value -/

theorem nat_uniq {g : GoNat} {n : Nat} (h : g.Ok ∧ g.val = n) : g = natOf n := by
  obtain ⟨s, b⟩ := g
  obtain ⟨h, rfl⟩ := h
  cases b with
  | none => simp only [GoNat.Ok] at h; simp [natOf, GoNat.val, h]
  | some m =>
    simp only [GoNat.Ok] at h
    have : ¬ m < 2 ^ 64 := by omega
    simp only [natOf, GoNat.val, Option.getD_some, this, ite_false, h.2]

theorem int_uniq {g : GoInt} {i : Int} (h : g.Ok ∧ g.val = i) : g = intOwned i := by
  obtain ⟨s, b⟩ := g
  obtain ⟨h, rfl⟩ := h
  cases b with
  | none => simp only [GoInt.Ok] at h; exact (if_pos (c := -2 ^ 63 ≤ s ∧ s < 2 ^ 63) h).symm
  | some m =>
    simp only [GoInt.Ok] at h
    have : ¬ (-2 ^ 63 ≤ m ∧ m < 2 ^ 63) := by omega
    simp only [intOwned, GoInt.val, Option.getD_some, this, ite_false, h.2]

theorem natBin {f : GoNat → GoNat → GoNat} {g : Nat → Nat → Nat}
    (h : ∀ a b : GoNat, a.Ok → b.Ok → (f a b).Ok ∧ (f a b).val = g a.val b.val) (a b : Nat) :
    f (natOf a) (natOf b) = natOf (g a b) := by
  have := h _ _ (natOf_spec a).1 (natOf_spec b).1
  rw [(natOf_spec a).2, (natOf_spec b).2] at this; exact nat_uniq this
theorem intBin {f : GoInt → GoInt → GoInt} {g : Int → Int → Int}
    (h : ∀ a b : GoInt, a.Ok → b.Ok → (f a b).Ok ∧ (f a b).val = g a.val b.val) (a b : Int) :
    f (intOwned a) (intOwned b) = intOwned (g a b) := by
  have := h _ _ (intOwned_spec a).1 (intOwned_spec b).1
  rw [(intOwned_spec a).2, (intOwned_spec b).2] at this; exact int_uniq this

theorem natLt_eq (a b : Nat) : decide (natCmp (natOf a) (natOf b) < 0) = decide (a < b) := by
  rw [decide_eq_decide, natCmp_lt_iff, (natOf_spec a).2, (natOf_spec b).2]
theorem natLe_eq (a b : Nat) : decide (natCmp (natOf a) (natOf b) ≤ 0) = decide (a ≤ b) := by
  rw [decide_eq_decide, natCmp_correct, (natOf_spec a).2, (natOf_spec b).2]
  constructor
  · intro h; repeat' split at h <;> omega
  · intro h; repeat' split <;> omega
theorem natEq_eq (a b : Nat) : natEq (natOf a) (natOf b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp only [natEq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← (natOf_spec a).2, ← (natOf_spec b).2]; simp [GoNat.val, h1, h2]
  · rintro rfl; exact ⟨rfl, rfl⟩
theorem intLt_eq (a b : Int) : decide (intCmp (intOwned a) (intOwned b) < 0) = decide (a < b) := by
  rw [decide_eq_decide, intCmp_correct, (intOwned_spec a).2, (intOwned_spec b).2]
  constructor
  · intro h; repeat' split at h <;> omega
  · intro h; repeat' split <;> omega
theorem intLe_eq (a b : Int) : decide (intCmp (intOwned a) (intOwned b) ≤ 0) = decide (a ≤ b) := by
  rw [decide_eq_decide, intCmp_correct, (intOwned_spec a).2, (intOwned_spec b).2]
  constructor
  · intro h; repeat' split at h <;> omega
  · intro h; repeat' split <;> omega
theorem intEq_eq (a b : Int) : intEq (intOwned a) (intOwned b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp only [intEq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← (intOwned_spec a).2, ← (intOwned_spec b).2]; simp [GoInt.val, h1, h2]
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem small_nat {n : Nat} (h : n < 2 ^ 64) : (⟨n, none⟩ : GoNat) = natOf n := by simp [natOf, h]

theorem low_mod {w n : Nat} (hw : w ≤ 64) : natLow64 (natOf n) % 2 ^ w = n % 2 ^ w := by
  rw [natLow64_eq (natOf_spec n).1, (natOf_spec n).2]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)

theorem runeLt_eq (a b : List Char) : runeLt a b = decide (a < b) := by
  induction a generalizing b with
  | nil => cases b <;> simp [runeLt]
  | cons x xs ih =>
    cases b with
    | nil => simp [runeLt]
    | cons y ys =>
      simp only [runeLt]
      have hl : x < y ↔ x.toNat < y.toNat := by
        rw [Char.lt_def, UInt32.lt_iff_toNat_lt]; rfl
      have he : x = y ↔ x.toNat = y.toNat :=
        ⟨congrArg _, fun h => Char.ext (UInt32.toNat_inj.mp h)⟩
      split
      · rename_i h
        rw [decide_eq_decide, List.cons_lt_cons_iff, hl, he]; simp [h]
      · rename_i h
        rw [ih, decide_eq_decide, List.cons_lt_cons_iff, hl, he]
        have : x.toNat = y.toNat := by simpa using h
        simp [this]

theorem ofNat_eq (a : Nat) : (Char.ofNat a).toNat = goCharOfNat (natOf a) := by
  have h := goCharOfNat_spec (natOf_spec a).1
  rw [(natOf_spec a).2] at h
  rw [← h]
  have hv : (goCharOfNat (natOf a)).isValidChar := by
    unfold goCharOfNat Nat.isValidChar
    dsimp only
    repeat' split
    all_goals omega
  exact Correctness.Runtime.TSString.ofNat_val_valid _ hv

/-! ## Each operation's Go gives what the operation gives -/

open Leanto.Verification.ToJS
section
attribute [local instance] goLang
variable [JHost] {D : Types}

theorem bin_u {o : Op} {w v1 v2 j1 j2 v} {f : Nat → Nat → Nat} (_hw : width w = true)
    (h1 : Rep D (.u w) v1 j1) (h2 : Rep D (.u w) v2 j2) (hr : o.run [v1, v2] = some v)
    (hf : ∀ a b, a < 2 ^ w → b < 2 ^ w → f a b < 2 ^ w)
    (run : ∀ a b, o.run [.nat a, .nat b] = some (.nat (f a b)))
    (n : ∀ a b, a < 2 ^ w → b < 2 ^ w → gop o [.num a, .num b] = some (.num (f a b))) :
    ∃ r, gop o [j1, j2] = some r ∧ Rep D (.u w) v r := by
  obtain ⟨x, rfl, hx, rfl⟩ := rep_u h1
  obtain ⟨y, rfl, hy, rfl⟩ := rep_u h2
  rw [run] at hr; cases hr
  exact ⟨_, n _ _ hx hy, .u (hf _ _ hx hy)⟩

theorem op_ok {o ts τ vs js v} (h : opTy D o ts = some τ) (hr : RepL D ts vs js) (hv : o.run vs = some v) :
    ∃ w, gop o js = some w ∧ Rep D τ v w := by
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
        | (rw [natBin natAdd_correct]; exact .nat)
        | (rw [natBin natSub_correct]; exact .nat)
        | (rw [natBin natMul_correct]; exact .nat)
        | (rw [natBin natDiv_correct]; exact .nat)
        | (rw [natBin natMod_correct]; exact .nat)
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
        | (rw [intBin intAdd_correct]; exact .int)
        | (rw [intBin intSub_correct]; exact .int)
        | (rw [intBin intMul_correct]; exact .int)
        | (rw [intBin intDiv_correct]; exact .int)
        | (rw [intBin intMod_correct]; exact .int)
        | (rw [intLt_eq]; exact rep_bool _)
        | (rw [intLe_eq]; exact rep_bool _)
        | (rw [intEq_eq]; exact rep_bool _)
  · -- intOfNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_nat h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    have := natToInt_correct _ (natOf_spec a).1
    rw [(natOf_spec a).2] at this
    exact ⟨_, rfl, by rw [int_uniq this]; exact .int⟩
  · -- intToNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_int h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, rfl, by
      have := intToNat_correct _ (intOwned_spec a).1
      rw [(intOwned_spec a).2] at this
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
      exact ⟨_, (if_pos ha).trans (by rw [small_nat ha]; rfl), .nat⟩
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
        (fun _ _ => rfl) (fun _ _ _ hb => by simp only [gop, sub_mod hb, Int.toNat_natCast])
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
        | (rw [runeLt_eq, show decide (a.toList < b.toList) = decide (a < b) from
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
      simp only [gop, hj, this.1, Option.bind_eq_bind, Option.bind_some, this.2, ite_true]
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
    have hs := goNatString_spec (natOf_spec a).1
    rw [(natOf_spec a).2] at hs
    exact ⟨_, rfl, by rw [hs]; exact .str⟩
  · -- charToNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl, hc⟩ := rep_char h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    have ha : a < 2 ^ 64 := by unfold Nat.isValidChar at hc; omega
    exact ⟨_, (if_pos ha).trans (by rw [small_nat ha]; rfl), .nat⟩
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
    exact ⟨_, by simp [gop, hj], .arr hr⟩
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
      exact ⟨_, by simp only [gop, hj, hk, Option.bind_eq_bind, Option.bind_some], list_rep (list_def ht) (replicate_append (replicate_reverse h3) h4)⟩
    · cases h
  · cases h


theorem goOK : @LangOK goLang _ where
  nat_null _ := rfl
  int_null _ := rfl
  u_null _ _ := rfl
  op_ok := op_ok
  charToNat {v w} h := by
    change gop _ _ = _ at h
    cases v <;> simp [gop] at h
    exact ⟨_, rfl, by rw [← h.2, small_nat h.1]; rfl⟩
  uToNat {k v w} _ h := by
    change gop _ _ = _ at h
    cases v <;> simp [gop] at h
    exact ⟨_, rfl, by rw [← h.2, small_nat h.1]; rfl⟩
  cmp {o c m n w} hc h := by
    change gop _ [.gnat _, .gnat _] = _ at h
    cases o <;> simp only [cmpOf, Option.some.injEq, reduceCtorEq] at hc <;> subst hc <;>
      (simp only [gop, natLt_eq, natLe_eq, natEq_eq, Option.some.injEq] at h; rw [← h]; rfl)
  charOfNat {n w} hv h := by
    change gop _ [.gnat _] = _ at h
    simp only [gop, Option.some.injEq] at h
    rw [← h, ← ofNat_eq]; exact congrArg J.num (Correctness.Runtime.TSString.ofNat_val_valid _ hv)

end
end Leanto.Backend.Go
