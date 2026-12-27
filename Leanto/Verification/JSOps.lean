import Leanto.Verification.LangOps
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-! Each operation's JavaScript gives what the operation gives. -/
namespace Leanto.Verification.ToJS
open Leanto.Verification Leanto.Core Correctness.Runtime
attribute [local instance] jsLang

variable [JHost] {D : Types}

theorem rep_nat_js {v w} (h : Rep D .nat v w) : ∃ n : Nat, v = .nat n ∧ w = .big n := rep_nat h
theorem rep_int_js {v w} (h : Rep D .int v w) : ∃ n, v = .int n ∧ w = .big n := rep_int h
/-- Below 64 bits a number, at 64 a bigint. -/
theorem rep_u_js {k v w} (h : Rep D (.u k) v w) :
    ∃ n : Nat, v = .nat n ∧ n < 2 ^ k ∧ w = if k = 64 then .big n else .num n := rep_u h

theorem jsOps : @LangOps jsLang where
  natAdd _ _ := rfl
  natSub _ _ := congrArg (fun a => some (J.big a)) (TS.natSub_correct _ _)
  natMul _ _ := rfl
  natDiv _ _ := congrArg (fun a => some (J.big a)) (TS.natDiv_correct _ _)
  natMod _ _ := congrArg (fun a => some (J.big a)) (TS.natMod_correct _ _)
  natLt _ _ := by simp only [Lang.op, Lang.nat, Lang.u, jop, Int.ofNat_lt]
  natLe _ _ := by simp only [Lang.op, Lang.nat, Lang.u, jop, Int.ofNat_le]
  natEq _ _ := by simp only [Lang.op, Lang.nat, Lang.u, jop, Int.natCast_inj]
  intAdd _ _ := rfl
  intSub _ _ := rfl
  intMul _ _ := rfl
  intDiv _ _ := congrArg (fun a => some (J.big a)) (TS.intDiv_correct _ _)
  intMod _ _ := congrArg (fun a => some (J.big a)) (TS.intMod_correct _ _)
  intLt _ _ := rfl
  intLe _ _ := rfl
  intEq _ _ := rfl
  intOfNat _ := rfl
  intToNat _ := congrArg (fun a => some (J.big a)) (TS.intToNat_correct _)
  uOfNat {w} _ a := by
    by_cases hw : w = 64
    · subst w; simp only [Lang.op, Lang.nat, Lang.u, jop, ite_true]; rfl
    · simp only [Lang.op, Lang.nat, Lang.u, jop, hw, ite_false]
      rw [show ((a : Int) % 2 ^ w).toNat = a % 2 ^ w by
        rw [show ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) by push_cast; rfl, ← Int.natCast_emod, Int.toNat_natCast]]
  uToNat {w a} _ _ := by by_cases hw : w = 64 <;> simp [Lang.op, Lang.nat, Lang.u, jop, hw]
  uAdd {w a b} _ _ _ := by by_cases hw : w = 64 <;> simp [Lang.op, Lang.nat, Lang.u, jop, hw]
  uSub {w a b} _ _ hb := by
    by_cases hw : w = 64
    · subst w; simp only [Lang.op, Lang.nat, Lang.u, jop, ite_true, sub_mod hb]
    · simp only [Lang.op, Lang.nat, Lang.u, jop, hw, ite_false, sub_mod hb, Int.toNat_natCast]
  uMul {w a b} _ _ _ := by by_cases hw : w = 64 <;> simp [Lang.op, Lang.nat, Lang.u, jop, hw]
  uXor {w a b} _ _ _ := by by_cases hw : w = 64 <;> simp [Lang.op, Lang.nat, Lang.u, jop, hw]
  uShr {w a b} _ _ _ := by by_cases hw : w = 64 <;> simp [Lang.op, Lang.nat, Lang.u, jop, hw]
  strEq _ _ := rfl
  strLt a b := by
    have := TSString.stringLt_correct a.toList b.toList
    simp only [String.ofList_toList] at this
    simp only [Lang.op, Lang.nat, Lang.u, jop, units, this]
  strAppend _ _ := rfl
  strChars a := by
    have := TSString.decodeCP_enc a.toList []
    simp only [List.append_nil, TSString.decodeCP_nil] at this
    simp only [Lang.op, Lang.nat, Lang.u, jop, units, this, List.map_map]; rfl
  strOfChars h1 h2 h3 := by simp only [Lang.op, Lang.nat, Lang.u, jop, h1, h2, h3, Option.bind_eq_bind, Option.bind_some, ite_true]
  natRepr _ := by simp only [Lang.op, Lang.nat, Lang.u, jop, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
  charToNat _ := rfl
  charOfNat a := by
    simp only [Lang.op, Lang.nat, Lang.u, jop, Int.natCast_nonneg, ite_true]
    by_cases hc : a.isValidChar
    · rw [ite_eq_left (by unfold Nat.isValidChar at hc; omega)]; exact congrArg (some <| J.num ·) (TSString.ofNat_val_valid a hc).symm
    · rw [ite_eq_right (by unfold Nat.isValidChar at hc; omega)]; exact congrArg (some <| J.num ·) (TSString.ofNat_val_invalid a hc).symm
  arrEmpty _ := rfl
  arrSize _ := rfl
  arrGet _ _ := by simp [Lang.op, Lang.nat, Lang.u, jop]
  arrSet _ h := by simp only [Lang.op, Lang.nat, Lang.u, jop, Int.toNat_natCast]; exact ite_eq_left ⟨Int.natCast_nonneg _, h⟩
  arrPush _ _ := rfl
  arrOfList h := by simp only [Lang.op, Lang.nat, Lang.u, jop, h, Option.map_some]
  arrToList _ := rfl
  arrAppend _ _ := rfl
  arrSlice _ _ _ := by simp only [Lang.op, Lang.nat, Lang.u, jop, Int.natCast_nonneg, and_self, ite_true, Int.toNat_natCast]
  listRevAppend h k := by simp only [Lang.op, Lang.nat, Lang.u, jop, h, k, Option.bind_eq_bind, Option.bind_some]

theorem jsOK : @LangOK jsLang _ :=
  have := jsOps
  LangOps.ok (fun _ => rfl) (fun _ => rfl) (fun w n => by show J.isNull (if w = 64 then _ else _) = false; split <;> rfl)
    (fun {v w} h => by change jop _ _ = _ at h; cases v <;> simp [jop] at h; exact ⟨_, rfl, h.symm⟩)
    (fun {k v w} hk h => by change jop _ _ = _ at h; cases v <;> simp [jop, hk] at h; exact ⟨_, rfl, h.symm⟩)

end Leanto.Verification.ToJS
