import Correctness.Eval.Prims

/-!
# Inversion lemmas for the IR evaluator (proofs-0.8, link 3)

What an *ok* run of the IR evaluator says: the first action of a bind ran, and
a primitive that returned did so by its arm (the arity probe that follows a
fault never returns).
-/

namespace Correctness.Eval

open Leanto.IR Leanto.IR.Eval

theorem runM_bind_inv {α β : Type} (x : EvalM α) (f : α → EvalM β) (p : Program) (s : EvalState)
    (b : β) (s2 : EvalState) (h : runM (x >>= f) p s = .ok (b, s2)) :
    ∃ a s1, runM x p s = .ok (a, s1) ∧ runM (f a) p s1 = .ok (b, s2) := by
  unfold runM at *
  rw [bind_run_eq] at h
  cases hx : (x.run p).run s with
  | error e => rw [hx] at h; cases h
  | ok r => rw [hx] at h; exact ⟨r.1, r.2, rfl, h⟩

theorem runM_pure {α : Type} (a : α) (p : Program) (s : EvalState) :
    runM (pure a : EvalM α) p s = .ok (a, s) := rfl

theorem runM_throw_ne {α : Type} {e : Fault} {p : Program} {s s' : EvalState} {v : α}
    (h : runM (throw e : EvalM α) p s = .ok (v, s')) : False := by
  cases h

theorem runM_failWith_ne {α : Type} {m : String} {p : Program} {s s' : EvalState} {v : α}
    (h : runM (failWith m : EvalM α) p s = .ok (v, s')) : False := by
  cases h

theorem evalPrim_ok (ap : Val → List Val → EvalM Val) (op : Prim) (args : List Val)
    (p : Program) (s s' : EvalState) (v : Val)
    (h : runM (evalPrim ap op args) p s = .ok (v, s')) :
    runM (evalPrimArms ap op args) p s = .ok (v, s') := by
  unfold evalPrim at h
  cases hx : runM (evalPrimArms ap op args) p s with
  | ok r => rw [runM_try_ok _ _ p s r hx] at h; exact h
  | error e =>
    rw [runM_try_error _ _ p s e hx] at h
    exfalso
    by_cases hn : isNoMeaningFault e = true
    · have hc : (!isNoMeaningFault e) = false := by simp [hn]
      rw [if_neg (by simp [hc])] at h
      obtain ⟨found, s1, _, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
      cases found with
      | none => exact runM_throw_ne h2
      | some k =>
        simp only at h2
        split at h2
        · exact runM_throw_ne h2
        · exact runM_failWith_ne h2
    · have hc : (!isNoMeaningFault e) = true := by simpa using hn
      rw [if_pos hc] at h
      exact runM_throw_ne h

/-! ### The arms of the primitives the tree translator takes at the binary operators -/

section arms
variable {ap : Val → List Val → EvalM Val} {p : Program} {s s' s1 s2 : EvalState} {a b v : Val}

theorem natOf_ok {n : Nat} (h : runM (natOf a) p s = .ok (n, s1)) : a = .nat n ∧ s1 = s := by
  cases a <;> simp only [natOf] at h <;> first
    | (cases h; exact ⟨rfl, rfl⟩)
    | exact (runM_failWith_ne h).elim

theorem boolOf_ok' {n : Bool} (h : runM (boolOf a) p s = .ok (n, s1)) : a = .bool n ∧ s1 = s := by
  cases a <;> simp only [boolOf] at h <;> first
    | (cases h; exact ⟨rfl, rfl⟩)
    | exact (runM_failWith_ne h).elim

theorem runM_pure_ok' {α : Type} {x y : α} (h : runM (pure x : EvalM α) p s = .ok (y, s')) :
    y = x ∧ s' = s := by
  have h5 := Except.ok.inj h
  exact ⟨(congrArg Prod.fst h5).symm, (congrArg Prod.snd h5).symm⟩

theorem strOf_ok {n : String} (h : runM (strOf a) p s = .ok (n, s1)) : a = .str n ∧ s1 = s := by
  cases a <;> simp only [strOf] at h <;> first
    | (cases h; exact ⟨rfl, rfl⟩)
    | exact (runM_failWith_ne h).elim

/-- An arm `return mk (← xOf a) (← yOf b)`, run to a value. -/
theorem bin_arm {α β : Type} {xOf : Val → EvalM α} {yOf : Val → EvalM β} {mk : α → β → Val}
    (h : runM (do let x ← xOf a; let y ← yOf b; pure (mk x y) : EvalM Val) p s = .ok (v, s')) :
    ∃ x y s1 s2, runM (xOf a) p s = .ok (x, s1) ∧ runM (yOf b) p s1 = .ok (y, s2) ∧ v = mk x y ∧ s' = s2 := by
  obtain ⟨x, s1, hx, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨y, s2, hy, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
  have h4 : (Except.ok (mk x y, s2) : Res Val) = .ok (v, s') := h3
  have h5 := Except.ok.inj h4
  exact ⟨x, y, s1, s2, hx, hy, (congrArg Prod.fst h5).symm, (congrArg Prod.snd h5).symm⟩

theorem arms_nat_add (h : runM (evalPrimArms ap .nat_add [a, b]) p s = .ok (v, s')) :
    ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (x + y) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hy
  exact ⟨x, y, rfl, rfl, rfl, rfl⟩


theorem arms_nat_mul (h : runM (evalPrimArms ap .nat_mul [a, b]) p s = .ok (v, s')) :
    ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (x * y) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hy
  exact ⟨x, y, rfl, rfl, rfl, rfl⟩

theorem arms_nat_eq (h : runM (evalPrimArms ap .nat_eq [a, b]) p s = .ok (v, s')) :
    ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .bool (decide (x = y)) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hy
  exact ⟨x, y, rfl, rfl, rfl, rfl⟩

theorem arms_nat_lt (h : runM (evalPrimArms ap .nat_lt [a, b]) p s = .ok (v, s')) :
    ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .bool (decide (x < y)) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hy
  exact ⟨x, y, rfl, rfl, rfl, rfl⟩

theorem arms_nat_le (h : runM (evalPrimArms ap .nat_le [a, b]) p s = .ok (v, s')) :
    ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .bool (decide (x ≤ y)) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hy
  exact ⟨x, y, rfl, rfl, rfl, rfl⟩

theorem arms_string_append (h : runM (evalPrimArms ap .string_append [a, b]) p s = .ok (v, s')) :
    ∃ x y, a = .str x ∧ b = .str y ∧ v = .str (x ++ y) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨rfl, rfl⟩ := strOf_ok hx
  obtain ⟨rfl, rfl⟩ := strOf_ok hy
  exact ⟨x, y, rfl, rfl, rfl, rfl⟩

theorem arms_string_eq (h : runM (evalPrimArms ap .string_eq [a, b]) p s = .ok (v, s')) :
    ∃ x y, a = .str x ∧ b = .str y ∧ v = .bool (decide (x = y)) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨rfl, rfl⟩ := strOf_ok hx
  obtain ⟨rfl, rfl⟩ := strOf_ok hy
  exact ⟨x, y, rfl, rfl, rfl, rfl⟩

theorem charOf_ok {a : Val} {c : Char} {p : Program} {s s1 : EvalState}
    (h : runM (charOf a) p s = .ok (c, s1)) : a = .char c ∧ s1 = s := by
  cases a <;> simp only [charOf] at h <;> first
    | (cases h; exact ⟨rfl, rfl⟩)
    | exact (runM_failWith_ne h).elim

theorem arms_char_eq (h : runM (evalPrimArms ap .char_eq [a, b]) p s = .ok (v, s')) :
    ∃ x y, a = .char x ∧ b = .char y ∧ v = .bool (decide (x = y)) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨rfl, rfl⟩ := charOf_ok hx
  obtain ⟨rfl, rfl⟩ := charOf_ok hy
  exact ⟨x, y, rfl, rfl, rfl, rfl⟩

/-- `a` is an integer value of value `x`: an `Int`, or a `Nat` (which `intOf` accepts). -/
def IntV (a : Val) (x : Int) : Prop := a = .int x ∨ ∃ n : Nat, a = .nat n ∧ x = n

theorem intOf_ok {n : Int} (h : runM (intOf a) p s = .ok (n, s1)) : IntV a n ∧ s1 = s := by
  cases a <;> simp only [intOf] at h <;> first
    | (cases h; exact ⟨Or.inl rfl, rfl⟩)
    | (cases h; exact ⟨Or.inr ⟨_, rfl, rfl⟩, rfl⟩)
    | exact (runM_failWith_ne h).elim

theorem arms_nat_sub (h : runM (evalPrimArms ap .nat_sub [a, b]) p s = .ok (v, s')) :
    ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (x - y) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hy
  exact ⟨x, y, rfl, rfl, rfl, rfl⟩

theorem arms_nat_div (h : runM (evalPrimArms ap .nat_div [a, b]) p s = .ok (v, s')) :
    ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (x / y) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hy
  exact ⟨x, y, rfl, rfl, rfl, rfl⟩

theorem arms_nat_mod (h : runM (evalPrimArms ap .nat_mod [a, b]) p s = .ok (v, s')) :
    ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (x % y) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hy
  exact ⟨x, y, rfl, rfl, rfl, rfl⟩

theorem arms_int_add (h : runM (evalPrimArms ap .int_add [a, b]) p s = .ok (v, s')) :
    ∃ x y, IntV a x ∧ IntV b y ∧ v = .int (x + y) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨ha, rfl⟩ := intOf_ok hx
  obtain ⟨hb, rfl⟩ := intOf_ok hy
  exact ⟨x, y, ha, hb, rfl, rfl⟩

theorem arms_int_sub (h : runM (evalPrimArms ap .int_sub [a, b]) p s = .ok (v, s')) :
    ∃ x y, IntV a x ∧ IntV b y ∧ v = .int (x - y) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨ha, rfl⟩ := intOf_ok hx
  obtain ⟨hb, rfl⟩ := intOf_ok hy
  exact ⟨x, y, ha, hb, rfl, rfl⟩

theorem arms_int_mul (h : runM (evalPrimArms ap .int_mul [a, b]) p s = .ok (v, s')) :
    ∃ x y, IntV a x ∧ IntV b y ∧ v = .int (x * y) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨ha, rfl⟩ := intOf_ok hx
  obtain ⟨hb, rfl⟩ := intOf_ok hy
  exact ⟨x, y, ha, hb, rfl, rfl⟩

theorem arms_int_div (h : runM (evalPrimArms ap .int_div [a, b]) p s = .ok (v, s')) :
    ∃ x y, IntV a x ∧ IntV b y ∧ v = .int (Int.ediv x y) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨ha, rfl⟩ := intOf_ok hx
  obtain ⟨hb, rfl⟩ := intOf_ok hy
  exact ⟨x, y, ha, hb, rfl, rfl⟩

theorem arms_int_mod (h : runM (evalPrimArms ap .int_mod [a, b]) p s = .ok (v, s')) :
    ∃ x y, IntV a x ∧ IntV b y ∧ v = .int (Int.emod x y) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨ha, rfl⟩ := intOf_ok hx
  obtain ⟨hb, rfl⟩ := intOf_ok hy
  exact ⟨x, y, ha, hb, rfl, rfl⟩

theorem arms_int_eq (h : runM (evalPrimArms ap .int_eq [a, b]) p s = .ok (v, s')) :
    ∃ x y, IntV a x ∧ IntV b y ∧ v = .bool (decide (x = y)) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨ha, rfl⟩ := intOf_ok hx
  obtain ⟨hb, rfl⟩ := intOf_ok hy
  exact ⟨x, y, ha, hb, rfl, rfl⟩

theorem arms_int_lt (h : runM (evalPrimArms ap .int_lt [a, b]) p s = .ok (v, s')) :
    ∃ x y, IntV a x ∧ IntV b y ∧ v = .bool (decide (x < y)) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨ha, rfl⟩ := intOf_ok hx
  obtain ⟨hb, rfl⟩ := intOf_ok hy
  exact ⟨x, y, ha, hb, rfl, rfl⟩

theorem arms_int_le (h : runM (evalPrimArms ap .int_le [a, b]) p s = .ok (v, s')) :
    ∃ x y, IntV a x ∧ IntV b y ∧ v = .bool (decide (x ≤ y)) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨ha, rfl⟩ := intOf_ok hx
  obtain ⟨hb, rfl⟩ := intOf_ok hy
  exact ⟨x, y, ha, hb, rfl, rfl⟩

/-- An arm `return mk (← xOf a)`, run to a value. -/
theorem un_arm {α : Type} {xOf : Val → EvalM α} {mk : α → Val}
    (h : runM (do let x ← xOf a; pure (mk x) : EvalM Val) p s = .ok (v, s')) :
    ∃ x s1, runM (xOf a) p s = .ok (x, s1) ∧ v = mk x ∧ s' = s1 := by
  obtain ⟨x, s1, hx, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  have h4 : (Except.ok (mk x, s1) : Res Val) = .ok (v, s') := h2
  have h5 := Except.ok.inj h4
  exact ⟨x, s1, hx, (congrArg Prod.fst h5).symm, (congrArg Prod.snd h5).symm⟩

theorem arms_bool_not (h : runM (evalPrimArms ap .bool_not [a]) p s = .ok (v, s')) :
    ∃ x, a = .bool x ∧ v = .bool (!x) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, rfl, rfl⟩ := un_arm h
  obtain ⟨rfl, rfl⟩ := boolOf_ok' hx
  exact ⟨x, rfl, rfl, rfl⟩

theorem arms_int_of_nat (h : runM (evalPrimArms ap .int_of_nat [a]) p s = .ok (v, s')) :
    ∃ x, a = .nat x ∧ v = .int (Int.ofNat x) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, rfl, rfl⟩ := un_arm h
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  exact ⟨x, rfl, rfl, rfl⟩

theorem arms_prod_mk (h : runM (evalPrimArms ap .prod_mk [a, b]) p s = .ok (v, s')) :
    v = .prod a b ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h
  exact ⟨rfl, rfl⟩

theorem arms_list_length (h : runM (evalPrimArms ap .list_length [a]) p s = .ok (v, s')) :
    ∃ l, (a = .list l ∨ a = .array l.toArray) ∧ v = .nat l.length ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, rfl, rfl⟩ := un_arm h
  cases a with
  | list xs =>
    simp only [seqOf] at hx
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' hx
    exact ⟨xs, Or.inl rfl, rfl, rfl⟩
  | array xs =>
    simp only [seqOf] at hx
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' hx
    exact ⟨xs.toList, Or.inr (by simp), by simp, rfl⟩
  | _ => simp only [seqOf] at hx; exact (runM_failWith_ne hx).elim

theorem arms_array_size (h : runM (evalPrimArms ap .array_size [a]) p s = .ok (v, s')) :
    ∃ l, (a = .list l ∨ a = .array l.toArray) ∧ v = .nat l.length ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, rfl, rfl⟩ := un_arm h
  cases a with
  | list xs =>
    simp only [arrayOf] at hx
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' hx
    exact ⟨xs, Or.inl rfl, by simp, rfl⟩
  | array xs =>
    simp only [arrayOf] at hx
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' hx
    exact ⟨x.toList, Or.inr (by simp), by simp, rfl⟩
  | _ => simp only [arrayOf] at hx; exact (runM_failWith_ne hx).elim

theorem arms_list_nil (h : runM (evalPrimArms ap .list_nil [] ) p s = .ok (v, s')) :
    v = .list [] ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h
  exact ⟨rfl, rfl⟩

theorem arms_prod_fst (h : runM (evalPrimArms ap .prod_fst [a]) p s = .ok (v, s')) :
    ∃ x y, a = .prod x y ∧ v = x ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  cases a with
  | prod x y =>
    simp only at h
    obtain ⟨hv, hs⟩ := runM_pure_ok' h
    exact ⟨x, y, rfl, hv, hs⟩
  | _ => simp only at h; exact (runM_failWith_ne h).elim

theorem arms_prod_snd (h : runM (evalPrimArms ap .prod_snd [a]) p s = .ok (v, s')) :
    ∃ x y, a = .prod x y ∧ v = y ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  cases a with
  | prod x y =>
    simp only at h
    obtain ⟨hv, hs⟩ := runM_pure_ok' h
    exact ⟨x, y, rfl, hv, hs⟩
  | _ => simp only at h; exact (runM_failWith_ne h).elim

theorem arms_int_to_nat (h : runM (evalPrimArms ap .int_to_nat [a]) p s = .ok (v, s')) :
    ∃ x, IntV a x ∧ v = .nat x.toNat ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, rfl, rfl⟩ := un_arm h
  obtain ⟨ha, rfl⟩ := intOf_ok hx
  exact ⟨x, ha, rfl, rfl⟩

theorem arms_int_nat_abs (h : runM (evalPrimArms ap .int_nat_abs [a]) p s = .ok (v, s')) :
    ∃ x, IntV a x ∧ v = .nat x.natAbs ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, rfl, rfl⟩ := un_arm h
  obtain ⟨ha, rfl⟩ := intOf_ok hx
  exact ⟨x, ha, rfl, rfl⟩

theorem arms_array_empty (h : runM (evalPrimArms ap .array_empty [] ) p s = .ok (v, s')) :
    v = .array #[] ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h
  exact ⟨rfl, rfl⟩

theorem arms_except_ok (h : runM (evalPrimArms ap .except_ok [a]) p s = .ok (v, s')) :
    v = .exc (.ok a) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨hv, hs⟩ := runM_pure_ok' h
  exact ⟨hv, hs⟩

theorem arms_except_error (h : runM (evalPrimArms ap .except_error [a]) p s = .ok (v, s')) :
    v = .exc (.error a) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨hv, hs⟩ := runM_pure_ok' h
  exact ⟨hv, hs⟩

end arms
end Correctness.Eval
