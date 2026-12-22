import Leanto.Verification.ToJSOps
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
theorem u_rep {w n : Nat} (hn : n < 2 ^ w) : Rep D (.u w) (.nat n) (if w = 64 then .big n else .num n) := .u hn

theorem bin_u {o : Op} {w v1 v2 j1 j2 v} {f : Nat → Nat → Nat} (_hw : width w = true)
    (h1 : Rep D (.u w) v1 j1) (h2 : Rep D (.u w) v2 j2) (hr : o.run [v1, v2] = some v)
    (hf : ∀ a b, a < 2 ^ w → b < 2 ^ w → f a b < 2 ^ w)
    (run : ∀ a b, o.run [.nat a, .nat b] = some (.nat (f a b)))
    (n : ∀ a b, w ≠ 64 → a < 2 ^ w → b < 2 ^ w → jop o [.num a, .num b] = some (.num (f a b)))
    (b : ∀ a b : Nat, w = 64 → a < 2 ^ w → b < 2 ^ w → jop o [.big a, .big b] = some (.big (f a b))) :
    ∃ r, jop o [j1, j2] = some r ∧ Rep D (.u w) v r := by
  obtain ⟨x, rfl, hx, hx'⟩ := rep_u_js h1
  obtain ⟨y, rfl, hy, hy'⟩ := rep_u_js h2
  rw [run] at hr; cases hr
  subst hx' hy'
  have hr := u_rep (D := D) (hf _ _ hx hy)
  by_cases hw : w = 64
  · rw [if_pos hw] at hr ⊢; rw [if_pos hw]; exact ⟨_, b _ _ hw hx hy, hr⟩
  · rw [if_neg hw] at hr ⊢; rw [if_neg hw]; exact ⟨_, n _ _ hw hx hy, hr⟩

theorem op_ok {o ts τ vs js v} (h : opTy D o ts = some τ) (hr : RepL D ts vs js) (hv : o.run vs = some v) :
    ∃ w, jop o js = some w ∧ Rep D τ v w := by
  unfold opTy at h
  split at h
  -- two naturals
  iterate 8
    · cases h
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      obtain ⟨a, rfl, rfl⟩ := rep_nat_js h1
      obtain ⟨b, rfl, rfl⟩ := rep_nat_js h2
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      refine ⟨_, rfl, ?_⟩
      first
        | exact .nat
        | (rw [TS.natSub_correct]; exact .nat)
        | (rw [TS.natDiv_correct]; exact .nat)
        | (rw [TS.natMod_correct]; exact .nat)
        | (simp only [Int.ofNat_lt, Int.ofNat_le, Int.natCast_inj]; exact rep_bool _)
  iterate 8
    · cases h
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      obtain ⟨a, rfl, rfl⟩ := rep_int_js h1
      obtain ⟨b, rfl, rfl⟩ := rep_int_js h2
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      refine ⟨_, rfl, ?_⟩
      first
        | exact .int
        | (rw [TS.intDiv_correct]; exact .int)
        | (rw [TS.intMod_correct]; exact .int)
        | exact rep_bool _
  · -- intOfNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_nat_js h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, rfl, .int⟩
  · -- intToNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_int_js h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, rfl, by rw [TS.intToNat_correct]; exact .nat⟩
  · -- uOfNat
    split at h
    · cases h
      obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
      obtain ⟨a, rfl, rfl⟩ := rep_nat_js h1
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      rename_i w _
      have := u_rep (D := D) (Nat.mod_lt a (Nat.two_pow_pos w))
      by_cases hw : w = 64
      · subst w; exact ⟨_, by simp only [jop, ite_true]; rfl, by simpa using this⟩
      · simp only [hw, ite_false] at this
        refine ⟨_, by simp only [jop, hw, ite_false]; rfl, ?_⟩
        rw [show ((a : Int) % 2 ^ w).toNat = a % 2 ^ w by
          rw [show ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) by push_cast; rfl, ← Int.natCast_emod, Int.toNat_natCast]]
        exact this
    · cases h
  · -- uToNat
    split at h
    · rename_i hw; cases h; obtain ⟨_, rfl⟩ := hw
      obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
      obtain ⟨a, rfl, _, h2⟩ := rep_u_js h1
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      subst h2
      refine ⟨_, ?_, .nat⟩
      split <;> (simp [jop, *] <;> rfl)
    · cases h
  · -- uAdd
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl, rfl⟩ := hw
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      exact bin_u (f := fun a b => (a + b) % 2 ^ _) hw h1 h2 hv (fun _ _ _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))
        (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ e _ _ => by subst e; simp [jop])
    · cases h
  · -- uSub
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl, rfl⟩ := hw
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      exact bin_u (f := fun a b => (2 ^ _ - b + a) % 2 ^ _) hw h1 h2 hv (fun _ _ _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))
        (fun _ _ => rfl) (fun _ _ _ _ hb => by simp only [jop, sub_mod hb, Int.toNat_natCast])
        (fun _ _ e _ hb => by subst e; simp only [jop, sub_mod hb])
    · cases h
  · -- uMul
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl, rfl⟩ := hw
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      exact bin_u (f := fun a b => a * b % 2 ^ _) hw h1 h2 hv (fun _ _ _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))
        (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ e _ _ => by subst e; simp [jop])
    · cases h
  · -- uXor
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl, rfl⟩ := hw
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      exact bin_u (f := fun a b => a ^^^ b) hw h1 h2 hv (fun _ _ => Nat.xor_lt_two_pow)
        (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    · cases h
  · -- uShr
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl, rfl⟩ := hw
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      exact bin_u (f := fun a b => a >>> (b % _)) hw h1 h2 hv (fun _ _ h _ => shr_lt _ h)
        (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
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
        | (have := TSString.stringLt_correct a.toList b.toList
           simp only [String.ofList_toList] at this
           simp only [units, this]; exact rep_bool _)
  · -- strChars
    obtain ⟨l, rfl, hl⟩ := list_of h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_str h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    refine ⟨_, rfl, ?_⟩
    have := TSString.decodeCP_enc a.toList []
    simp only [List.append_nil, TSString.decodeCP_nil] at this
    rw [units, this, enc_chars, List.map_map]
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
      simp only [jop, hj, this.1, Option.bind_eq_bind, Option.bind_some, this.2, ite_true]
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
    obtain ⟨a, rfl, rfl⟩ := rep_nat_js h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, rfl, by simpa using .str⟩
  · -- charToNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl, _⟩ := rep_char h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, rfl, .nat⟩
  · -- charOfNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_nat_js h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    refine ⟨_, rfl, ?_⟩
    have hv : (Char.ofNat a).toNat = if (a : Int) < 0xD800 ∨ (0xDFFF < (a : Int) ∧ (a : Int) < 0x110000) then (a : Int).toNat else 0 := by
      by_cases hc : a.isValidChar
      · rw [ite_eq_left (by unfold Nat.isValidChar at hc; omega)]; exact TSString.ofNat_val_valid a hc
      · rw [ite_eq_right (by unfold Nat.isValidChar at hc; omega)]; exact TSString.ofNat_val_invalid a hc
    rw [← hv]; exact .char (valid_char _)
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
    obtain ⟨i, rfl, rfl⟩ := rep_nat_js h2
    simp only [Op.run] at hv
    have hi := (List.getElem?_eq_some_iff.mp hv).1
    obtain ⟨v', j, a, b, c⟩ := h3.get (i := i) (t := τ) (by simp [hi])
    rw [hv] at a; cases a
    exact ⟨j, by simpa [jop] using b, c⟩
  · -- arrSet
    split at h
    · cases h; subst_vars
      obtain ⟨_, _, _, _, _, _, rfl, rfl, h1, h2, h3⟩ := repL3 hr
      obtain ⟨xs, ys, rfl, rfl, h4⟩ := rep_arr h1
      obtain ⟨i, rfl, rfl⟩ := rep_nat_js h2
      simp only [Op.run] at hv
      split at hv
      · cases hv; exact ⟨_, rfl, .arr (by simpa using replicate_set h4 h3 i)⟩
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
    exact ⟨_, by simp [jop, hj], .arr hr⟩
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
    obtain ⟨a, rfl, rfl⟩ := rep_nat_js h2
    obtain ⟨b, rfl, rfl⟩ := rep_nat_js h3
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
      exact ⟨_, by simp only [jop, hj, hk, Option.bind_eq_bind, Option.bind_some], list_rep (list_def ht) (replicate_append (replicate_reverse h3) h4)⟩
    · cases h
  · cases h

theorem jsOK : @LangOK jsLang _ where
  nat_null _ := rfl
  int_null _ := rfl
  u_null w n := by show J.isNull (if w = 64 then _ else _) = false; split <;> rfl
  op_ok := op_ok
  charToNat {v w} h := by
    change jop _ _ = _ at h
    cases v <;> simp [jop] at h
    exact ⟨_, rfl, h.symm⟩
  uToNat {k v w} hk h := by
    change jop _ _ = _ at h
    cases v <;> simp [jop, hk] at h
    exact ⟨_, rfl, h.symm⟩
  cmp {o c m n w} hc h := by
    change jop _ [.big _, .big _] = _ at h
    cases o <;> simp only [cmpOf, Option.some.injEq, reduceCtorEq] at hc <;> subst hc <;>
      (simp [jop] at h; rw [← h]; simp [Cmp.run] <;> omega)
  charOfNat {n w} hv h := by
    change jop _ [.big _] = _ at h
    simp only [Nat.isValidChar] at hv
    simp only [jop, Option.some.injEq] at h
    rw [ite_eq_left (by omega)] at h; rw [← h]; rfl

end Leanto.Verification.ToJS
