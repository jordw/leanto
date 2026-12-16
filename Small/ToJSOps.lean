import Small.ToJSRep
/-! Each operation's JavaScript gives what the operation gives. -/
namespace Small.ToJS
open Small Correctness.Runtime

variable {D : Types}

theorem rep_nat {v w} (h : Rep D .nat v w) : ∃ n : Nat, v = .nat n ∧ w = .big n := by cases h; exact ⟨_, rfl, rfl⟩
theorem rep_int {v w} (h : Rep D .int v w) : ∃ n, v = .int n ∧ w = .big n := by cases h; exact ⟨_, rfl, rfl⟩
theorem rep_str {v w} (h : Rep D .str v w) : ∃ s, v = .str s ∧ w = .str s := by cases h; exact ⟨_, rfl, rfl⟩
theorem rep_char {v w} (h : Rep D .char v w) : ∃ n : Nat, v = .nat n ∧ w = .num n ∧ n.isValidChar := by
  cases h with | char h => exact ⟨_, rfl, rfl, h⟩
theorem rep_arr {t v w} (h : Rep D (.arr t) v w) :
    ∃ xs js, v = .arr xs ∧ w = .arr js ∧ RepL D (List.replicate xs.length t) xs js := by
  cases h with | arr h => exact ⟨_, _, rfl, rfl, h⟩
/-- Below 64 bits a number, at 64 a bigint. -/
theorem rep_u {k v w} (h : Rep D (.u k) v w) :
    ∃ n : Nat, v = .nat n ∧ n < 2 ^ k ∧ ((k ≠ 64 ∧ w = .num n) ∨ (k = 64 ∧ w = .big n)) := by
  cases h with
  | u h1 h2 => exact ⟨_, rfl, h2, .inl ⟨h1, rfl⟩⟩
  | u64 h => exact ⟨_, rfl, h, .inr ⟨rfl, rfl⟩⟩

theorem repL0 {vs js} (h : RepL D [] vs js) : vs = [] ∧ js = [] := by cases h; exact ⟨rfl, rfl⟩
theorem repL1 {a vs js} (h : RepL D [a] vs js) : ∃ v j, vs = [v] ∧ js = [j] ∧ Rep D a v j := by
  cases h with | cons h t => cases t; exact ⟨_, _, rfl, rfl, h⟩
theorem repL2 {a b vs js} (h : RepL D [a, b] vs js) :
    ∃ v j v' j', vs = [v, v'] ∧ js = [j, j'] ∧ Rep D a v j ∧ Rep D b v' j' := by
  cases h with | cons h t => obtain ⟨_, _, rfl, rfl, h'⟩ := repL1 t; exact ⟨_, _, _, _, rfl, rfl, h, h'⟩
theorem repL3 {a b c vs js} (h : RepL D [a, b, c] vs js) :
    ∃ v j v' j' v'' j'', vs = [v, v', v''] ∧ js = [j, j', j''] ∧ Rep D a v j ∧ Rep D b v' j' ∧ Rep D c v'' j'' := by
  cases h with | cons h t => obtain ⟨_, _, _, _, rfl, rfl, h', h''⟩ := repL2 t; exact ⟨_, _, _, _, _, _, rfl, rfl, h, h', h''⟩

theorem rep_bool (b : Bool) : Rep D boolTy (vBool b) (.bool b) := by
  cases b
  · exact .data (l := "Bool") (d := boolDef) (t := 0) (c := "false") (fs := []) (by simp [Types.get]) rfl .nil
  · exact .data (l := "Bool") (d := boolDef) (t := 1) (c := "true") (fs := []) (by simp [Types.get]) rfl .nil

/-! ## Arrays and lists -/

theorem replicate_push {t : Ty} {xs js x j} (h : RepL D (List.replicate xs.length t) xs js) (hx : Rep D t x j) :
    RepL D (List.replicate (xs ++ [x]).length t) (xs ++ [x]) (js ++ [j]) := by
  induction xs generalizing js with
  | nil => cases h; exact .cons hx .nil
  | cons a xs ih => cases h with | cons h1 h2 => exact .cons h1 (ih h2)

theorem replicate_set {t : Ty} {xs js x j} (h : RepL D (List.replicate xs.length t) xs js) (hx : Rep D t x j) :
    ∀ i, RepL D (List.replicate (xs.set i x).length t) (xs.set i x) (js.set i j) := by
  induction xs generalizing js with
  | nil => intro i; cases h; exact .nil
  | cons a xs ih =>
    cases h with
    | cons h1 h2 =>
      intro i
      cases i with
      | zero => simpa [List.replicate_succ] using RepL.cons hx h2
      | succ i => exact .cons h1 (ih h2 i)

theorem list_def {l t} (h : elemOf D l = some t) : D.get l = some (listDef t l) := by
  unfold elemOf at h
  cases hd : D.get l with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h; simp only at h
    split at h
    · split at h
      · rename_i he; cases h; exact congrArg some he
      · cases h
    · cases h

theorem rep_list {l : String} {t : Ty} (hd : D.get l = some (listDef t l)) : ∀ {v w xs}, v.list? = some xs → Rep D (.data l) v w →
    ∃ js, w.list? = some js ∧ RepL D (List.replicate xs.length t) xs js := by
  intro v
  induction v using V.list?.induct with
  | case1 =>
    intro w xs hx h
    simp [V.list?] at hx; subst hx
    cases h with
    | data h1 h2 h3 =>
      rw [hd] at h1; cases h1; simp [listDef] at h2; obtain ⟨rfl, rfl⟩ := h2; cases h3
      exact ⟨[], rfl, .nil⟩
  | case2 x tl ih =>
    intro w xs hx h
    simp only [V.list?, Option.map_eq_some_iff] at hx
    obtain ⟨ys, hy, rfl⟩ := hx
    cases h with
    | data h1 h2 h3 =>
      rw [hd] at h1; cases h1; simp [listDef] at h2; obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨_, j, _, j', e1, rfl, a, b⟩ := repL2 h3
      cases e1
      obtain ⟨js, hj, hr⟩ := ih hy b
      exact ⟨j :: js, by simp [listDef, build, J.list?, hj], .cons a hr⟩
  | case3 v h1 h2 => intro w xs hx; unfold V.list? at hx; split at hx <;> simp_all

theorem list_rep {l : String} {t : Ty} (hd : D.get l = some (listDef t l)) : ∀ {xs js}, RepL D (List.replicate xs.length t) xs js →
    Rep D (.data l) (vList xs) (jlist js) := by
  intro xs
  induction xs with
  | nil => intro js h; cases h; exact .data (fs := []) (c := "nil") hd rfl .nil
  | cons x xs ih =>
    intro js h
    cases h with
    | cons h1 h2 => exact .data (t := 1) (fs := [("head", t), ("tail", .data l)]) (c := "cons") hd rfl (.cons h1 (.cons (ih h2) .nil))

theorem list_of {t τ} (h : listOf D t = some τ) : ∃ l, τ = .data l ∧ D.get l = some (listDef t l) := by
  unfold listOf at h
  simp only at h
  split at h
  · rename_i hd; cases h; exact ⟨_, rfl, hd⟩
  · cases h

/-! ## Characters -/

theorem valid_char (c : Char) : c.toNat.isValidChar := by
  have := TSString.char_valid c
  show c.val.toNat < 0xD800 ∨ (0xDFFF < c.val.toNat ∧ c.val.toNat < 0x110000)
  omega

theorem chars_list {v cs} (h : V.chars? v = some cs) : ∃ ns : List Nat, v.list? = some (ns.map .nat) ∧ cs = ns.map Char.ofNat := by
  induction v using V.chars?.induct generalizing cs with
  | case1 => simp [V.chars?] at h; subst h; exact ⟨[], rfl, rfl⟩
  | case2 n t ih =>
    simp only [V.chars?, Option.map_eq_some_iff] at h
    obtain ⟨ds, hd, rfl⟩ := h
    obtain ⟨ns, a, b⟩ := ih hd
    exact ⟨n :: ns, by simp [V.list?, a], by simp [b]⟩
  | case3 v h1 h2 => unfold V.chars? at h; split at h <;> simp_all

theorem nums_rep {ns js} (h : RepL D (List.replicate (ns.map V.nat).length .char) (ns.map V.nat) js) :
    J.nums? js = some ns ∧ ns.all (fun n => decide n.isValidChar) = true := by
  induction ns generalizing js with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons n ns ih =>
    cases h with
    | cons h1 h2 =>
      obtain ⟨m, e, rfl, hv⟩ := rep_char h1
      cases e
      have := ih h2
      exact ⟨by simp [J.nums?, this.1], by simp [hv]; simpa using this.2⟩

theorem enc_chars (cs : List Char) : (enc cs : V) = vList (cs.map fun c => .nat c.toNat) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (fun r => V.con 1 [.nat c.toNat, r]) ih

theorem chars_rep (cs : List Char) : RepL D (List.replicate (cs.map fun c => V.nat c.toNat).length .char)
    (cs.map fun c => V.nat c.toNat) (cs.map fun c => J.num c.toNat) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih => exact .cons (.char (valid_char c)) ih

/-! ## Fixed widths -/

theorem width_le {w : Nat} (h : width w = true) : 0 < w ∧ w ≤ 64 := by simp [width] at h; omega

theorem u_rep {w n : Nat} (hn : n < 2 ^ w) : Rep D (.u w) (.nat n) (if w = 64 then .big n else .num n) := by
  split
  · subst w; exact .u64 hn
  · exact .u ‹_› hn

theorem sub_mod {a b k : Nat} (hb : b < 2 ^ k) : (((a : Int) - b) % 2 ^ k) = (((2 ^ k - b + a) % 2 ^ k : Nat) : Int) := by
  have h : ((2 ^ k - b + a : Nat) : Int) = ((a : Int) - b) + 2 ^ k := by
    rw [Int.natCast_add, Int.ofNat_sub (Nat.le_of_lt hb)]; push_cast; omega
  rw [Int.natCast_emod, h]; push_cast; simp

theorem bin_u {o : Op} {w v1 v2 j1 j2 v} {f : Nat → Nat → Nat} (_hw : width w = true)
    (h1 : Rep D (.u w) v1 j1) (h2 : Rep D (.u w) v2 j2) (hr : o.run [v1, v2] = some v)
    (hf : ∀ a b, a < 2 ^ w → b < 2 ^ w → f a b < 2 ^ w)
    (run : ∀ a b, o.run [.nat a, .nat b] = some (.nat (f a b)))
    (n : ∀ a b, w ≠ 64 → a < 2 ^ w → b < 2 ^ w → jop o [.num a, .num b] = some (.num (f a b)))
    (b : ∀ a b : Nat, w = 64 → a < 2 ^ w → b < 2 ^ w → jop o [.big a, .big b] = some (.big (f a b))) :
    ∃ r, jop o [j1, j2] = some r ∧ Rep D (.u w) v r := by
  obtain ⟨x, rfl, hx, hx'⟩ := rep_u h1
  obtain ⟨y, rfl, hy, hy'⟩ := rep_u h2
  rw [run] at hr; cases hr
  rcases hx' with ⟨a1, rfl⟩ | ⟨a1, rfl⟩ <;> rcases hy' with ⟨a2, rfl⟩ | ⟨a2, rfl⟩ <;> first | contradiction | skip
  · exact ⟨_, n _ _ a1 hx hy, .u a1 (hf _ _ hx hy)⟩
  · refine ⟨_, b _ _ a1 hx hy, ?_⟩; have := hf _ _ hx hy; subst a1; exact .u64 this

theorem shr_lt {a w : Nat} (k : Nat) (h : a < 2 ^ w) : a >>> k < 2 ^ w := by
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h

theorem op_ok {o ts τ vs js v} (h : opTy D o ts = some τ) (hr : RepL D ts vs js) (hv : o.run vs = some v) :
    ∃ w, jop o js = some w ∧ Rep D τ v w := by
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
        | (rw [TS.natSub_correct]; exact .nat)
        | (rw [TS.natDiv_correct]; exact .nat)
        | (rw [TS.natMod_correct]; exact .nat)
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
        | (rw [TS.intDiv_correct]; exact .int)
        | (rw [TS.intMod_correct]; exact .int)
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
    exact ⟨_, rfl, by rw [TS.intToNat_correct]; exact .nat⟩
  · -- uOfNat
    split at h
    · cases h
      obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
      obtain ⟨a, rfl, rfl⟩ := rep_nat h1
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
    · cases h; subst_vars
      obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
      obtain ⟨a, rfl, _, h2⟩ := rep_u h1
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      rcases h2 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
      · exact ⟨_, by simp [jop, h3], .nat⟩
      · exact ⟨_, by simp [jop, h3], .nat⟩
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
  · -- natRepr
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_nat h1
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
    obtain ⟨a, rfl, rfl⟩ := rep_nat h1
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
    rw [← h2.length.2]; exact .nat
  · -- arrGet
    cases h
    obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
    obtain ⟨xs, ys, rfl, rfl, h3⟩ := rep_arr h1
    obtain ⟨i, rfl, rfl⟩ := rep_nat h2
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
      obtain ⟨i, rfl, rfl⟩ := rep_nat h2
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
  · cases h

end Small.ToJS
