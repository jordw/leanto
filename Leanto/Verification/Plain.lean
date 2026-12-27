import Leanto.Verification.LangOps
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# The operations of Python, Ruby and Java, in Lean's own arithmetic

What each operation gives in the proved tree, for the languages that hold a whole number of any size as one value, and text as
characters. That their runtimes' own functions give this is proved in each language's *Laws.lean and *RtProof.lean.
-/
namespace Leanto.Verification.Plain
open Leanto.Verification Leanto.Core

/-! ## The operations -/

def plainOp : Op → List J → Option J
  | .natAdd, [.big a, .big b] | .intAdd, [.big a, .big b] => some (.big (a + b))
  | .natMul, [.big a, .big b] | .intMul, [.big a, .big b] => some (.big (a * b))
  | .intSub, [.big a, .big b] => some (.big (a - b))
  | .natSub, [.big a, .big b] => some (.big ((a.toNat - b.toNat : Nat)))
  | .natDiv, [.big a, .big b] => some (.big ((a.toNat / b.toNat : Nat)))
  | .natMod, [.big a, .big b] => some (.big ((a.toNat % b.toNat : Nat)))
  | .intDiv, [.big a, .big b] => some (.big (a / b))
  | .intMod, [.big a, .big b] => some (.big (a % b))
  | .natLt, [.big a, .big b] | .intLt, [.big a, .big b] => some (.bool (decide (a < b)))
  | .natLe, [.big a, .big b] | .intLe, [.big a, .big b] => some (.bool (decide (a ≤ b)))
  | .natEq, [.big a, .big b] | .intEq, [.big a, .big b] => some (.bool (decide (a = b)))
  | .intOfNat, [.big a] => some (.big a)
  -- `a if a > 0 else 0`
  | .intToNat, [.big a] => some (.big (a.toNat))
  -- `a & 0xff`
  | .uOfNat w, [.big a] => some (.num (a.toNat % 2 ^ w))
  -- the same `int`
  | .uToNat _, [.num a] | .charToNat, [.num a] => some (.big a)
  -- `(a + b) & 0xff`; a negative number's bits go on for ever, so `&` gives its remainder
  | .uAdd w, [.num a, .num b] => some (.num ((a + b) % 2 ^ w))
  | .uSub w, [.num a, .num b] => some (.num (((a : Int) - b) % 2 ^ w).toNat)
  | .uMul w, [.num a, .num b] => some (.num (a * b % 2 ^ w))
  | .uXor _, [.num a, .num b] => some (.num (a ^^^ b))
  -- `a >> (b & (w - 1))`
  | .uShr w, [.num a, .num b] => some (.num (a >>> (b % w)))
  | .strEq, [.str a, .str b] => some (.bool (decide (a = b)))
  | .strLt, [.str a, .str b] => some (.bool (decide (a < b)))
  | .strAppend, [.str a, .str b] => some (.str (a ++ b))
  -- `ord` of each
  | .strChars, [.str a] => some (jlist (a.toList.map fun c => .num c.toNat))
  -- `chr` of each; a surrogate is outside the model
  | .strOfChars, [l] => do
    let ns ← J.nums? (← l.list?)
    if ns.all fun n => decide n.isValidChar then some (.str (String.ofList (ns.map Char.ofNat))) else none
  -- the two that are defined by what they return: tested, not derived
  | .natRepr, [.big a] => some (.str (Nat.repr a.toNat))
  | .charOfNat, [.big a] => some (.num (Char.ofNat a.toNat).toNat)
  | .arrEmpty _, [] => some (.arr [])
  | .arrSize, [.arr xs] => some (.big xs.length)
  | .arrGet, [.arr xs, .big i] => xs[i.toNat]?
  | .arrSet, [.arr xs, .big i, x] => if i.toNat < xs.length then some (.arr (xs.set i.toNat x)) else none
  | .arrPush, [.arr xs, x] => some (.arr (xs ++ [x]))
  | .arrOfList, [l] => l.list?.map .arr
  | .arrToList, [.arr xs] => some (jlist xs)
  | .arrAppend, [.arr xs, .arr ys] => some (.arr (xs ++ ys))
  | .listRevAppend, [l, k] => do some (jlist ((← l.list?).reverse ++ (← k.list?)))
  | .arrSlice, [.arr xs, .big a, .big b] => some (.arr ((xs.drop a.toNat).take (b.toNat - a.toNat)))
  | _, _ => none

@[reducible] def plainLang : Lang where
  nat n := .big n
  int i := .big i
  u _ n := .num n
  op := plainOp

/-! ## Each gives what the core's operation gives -/

open Leanto.Verification.ToJS
section
attribute [local instance] plainLang
variable [JHost] {D : Types}

theorem plainOps : @LangOps plainLang where
  natAdd _ _ := rfl
  natSub _ _ := rfl
  natMul _ _ := rfl
  natDiv _ _ := rfl
  natMod _ _ := rfl
  natLt _ _ := by simp only [Lang.op, Lang.nat, plainOp, Int.ofNat_lt]
  natLe _ _ := by simp only [Lang.op, Lang.nat, plainOp, Int.ofNat_le]
  natEq _ _ := by simp only [Lang.op, Lang.nat, plainOp, Int.natCast_inj]
  intAdd _ _ := rfl
  intSub _ _ := rfl
  intMul _ _ := rfl
  intDiv _ _ := rfl
  intMod _ _ := rfl
  intLt _ _ := rfl
  intLe _ _ := rfl
  intEq _ _ := rfl
  intOfNat _ := rfl
  intToNat _ := rfl
  uOfNat _ _ := rfl
  uToNat _ _ := rfl
  uAdd _ _ _ := rfl
  uSub _ _ hb := by simp only [Lang.op, Lang.u, plainOp, sub_mod hb, Int.toNat_natCast]
  uMul _ _ _ := rfl
  uXor _ _ _ := rfl
  uShr _ _ _ := rfl
  strEq _ _ := rfl
  strLt _ _ := rfl
  strAppend _ _ := rfl
  strChars _ := rfl
  strOfChars h1 h2 h3 := by simp only [Lang.op, Lang.nat, plainOp, h1, h2, h3, Option.bind_eq_bind, Option.bind_some, ite_true]
  natRepr _ := rfl
  charToNat _ := rfl
  charOfNat _ := rfl
  arrEmpty _ := rfl
  arrSize _ := rfl
  arrGet _ _ := rfl
  arrSet _ h := ite_eq_left h
  arrPush _ _ := rfl
  arrOfList h := by simp only [Lang.op, Lang.nat, plainOp, h, Option.map_some]
  arrToList _ := rfl
  arrAppend _ _ := rfl
  arrSlice _ _ _ := rfl
  listRevAppend h k := by simp only [Lang.op, Lang.nat, plainOp, h, k, Option.bind_eq_bind, Option.bind_some]

theorem plainOK : @LangOK plainLang _ :=
  have := plainOps
  LangOps.ok (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun {v w} h => by change plainOp _ _ = _ at h; cases v <;> simp [plainOp] at h; exact ⟨_, rfl, h.symm⟩)
    (fun {k v w} hk h => by change plainOp _ _ = _ at h; cases v <;> simp [plainOp] at h; exact ⟨_, rfl, h.symm⟩)

end
end Leanto.Verification.Plain
