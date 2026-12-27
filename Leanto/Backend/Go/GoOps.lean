import Leanto.Verification.LangOps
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
  | .natRepr, [.gnat a] => some (.str (goNatString a))
  | .charOfNat, [.gnat a] => some (.num (goCharOfNat a))
  | .arrEmpty _, [] => some (.arr [])
  | .arrSize, [.arr xs] => some (.gnat (natOf xs.length))
  | .arrGet, [.arr xs, .gnat i] => xs[i.val]?
  -- rt.SetAt panics where there is no such element
  | .arrSet, [.arr xs, .gnat i, x] => if i.val < xs.length then some (.arr (xs.set i.val x)) else none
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

theorem goOps : @LangOps goLang where
  natAdd _ _ := congrArg (some <| J.gnat ·) (natBin natAdd_correct _ _)
  natSub _ _ := congrArg (some <| J.gnat ·) (natBin natSub_correct _ _)
  natMul _ _ := congrArg (some <| J.gnat ·) (natBin natMul_correct _ _)
  natDiv _ _ := congrArg (some <| J.gnat ·) (natBin natDiv_correct _ _)
  natMod _ _ := congrArg (some <| J.gnat ·) (natBin natMod_correct _ _)
  natLt _ _ := congrArg (some <| J.bool ·) (natLt_eq _ _)
  natLe _ _ := congrArg (some <| J.bool ·) (natLe_eq _ _)
  natEq _ _ := congrArg (some <| J.bool ·) (natEq_eq _ _)
  intAdd _ _ := congrArg (some <| J.gint ·) (intBin intAdd_correct _ _)
  intSub _ _ := congrArg (some <| J.gint ·) (intBin intSub_correct _ _)
  intMul _ _ := congrArg (some <| J.gint ·) (intBin intMul_correct _ _)
  intDiv _ _ := congrArg (some <| J.gint ·) (intBin intDiv_correct _ _)
  intMod _ _ := congrArg (some <| J.gint ·) (intBin intMod_correct _ _)
  intLt _ _ := congrArg (some <| J.bool ·) (intLt_eq _ _)
  intLe _ _ := congrArg (some <| J.bool ·) (intLe_eq _ _)
  intEq _ _ := congrArg (some <| J.bool ·) (intEq_eq _ _)
  intOfNat a := congrArg (some <| J.gint ·) (int_uniq (by have := natToInt_correct _ (natOf_spec a).1; rwa [(natOf_spec a).2] at this))
  intToNat a := congrArg (some <| J.gnat ·) (nat_uniq (by have := intToNat_correct _ (intOwned_spec a).1; rwa [(intOwned_spec a).2] at this))
  uOfNat hw _ := congrArg (some <| J.num ·) (low_mod (width_le hw).2)
  uToNat hw ha := by
    have ha := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (width_le hw).2)
    exact (ite_eq_left ha).trans (congrArg (fun a => some (J.gnat a)) (small_nat ha))
  uAdd _ _ _ := rfl
  uSub _ _ hb := by simp only [Lang.op, Lang.u, gop, sub_mod hb, Int.toNat_natCast]
  uMul _ _ _ := rfl
  uXor _ _ _ := rfl
  uShr _ _ _ := rfl
  strEq _ _ := rfl
  strLt a b := congrArg (some <| J.bool ·) ((runeLt_eq _ _).trans (decide_eq_decide.mpr String.lt_iff.symm))
  strAppend _ _ := rfl
  strChars _ := rfl
  strOfChars h1 h2 h3 := by simp only [Lang.op, Lang.nat, gop, h1, h2, h3, Option.bind_eq_bind, Option.bind_some, ite_true]
  natRepr a := by have h := goNatString_spec (natOf_spec a).1; rw [(natOf_spec a).2] at h; simp only [Lang.op, Lang.nat, gop, h]
  charToNat {a} h := by
    have ha := (show a < 2 ^ 64 by unfold Nat.isValidChar at h; omega)
    exact (ite_eq_left ha).trans (congrArg (fun a => some (J.gnat a)) (small_nat ha))
  charOfNat a := congrArg (some <| J.num ·) ((ofNat_eq a).symm)
  arrEmpty _ := rfl
  arrSize _ := rfl
  arrGet _ i := by simp only [Lang.op, Lang.nat, gop, (natOf_spec i).2]
  arrSet {xs i} x h := (ite_eq_left (by rw [(natOf_spec i).2]; exact h)).trans (by rw [(natOf_spec i).2])
  arrPush _ _ := rfl
  arrOfList h := by simp only [Lang.op, Lang.nat, gop, h, Option.map_some]
  arrToList _ := rfl
  arrAppend _ _ := rfl
  arrSlice _ a b := by simp only [Lang.op, Lang.nat, gop, (natOf_spec a).2, (natOf_spec b).2]
  listRevAppend h k := by simp only [Lang.op, Lang.nat, gop, h, k, Option.bind_eq_bind, Option.bind_some]

theorem goOK : @LangOK goLang _ :=
  have := goOps
  LangOps.ok (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun {v w} h => by change gop _ _ = _ at h; cases v <;> simp [gop] at h; exact ⟨_, rfl, h.2.symm.trans (congrArg J.gnat (small_nat h.1))⟩)
    (fun {k v w} hk h => by change gop _ _ = _ at h; cases v <;> simp [gop] at h; exact ⟨_, rfl, h.2.symm.trans (congrArg J.gnat (small_nat h.1))⟩)

end
end Leanto.Backend.Go
