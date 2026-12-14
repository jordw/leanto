import Correctness.Passes.UnrecurseRename

/-!
# Unrecurse: list cursors (`cursorize`), the environments and the expressions

`cursorize` (Leanto/IR.lean, "List cursors") gives a list parameter `p` an index `i`: the
loop keeps `p`'s whole list `L` and `i = k`, where the original held `L.drop k` in `p`;
a tail bound by matching `p` (offset `o` in `offs`) is `L.drop (k + o)`, and any other use
of such a list becomes `list_drop [p, i + o]` (`cursorFix`).

The transformed loop's environment is a function of the original's (`cuF`): the names the
transformed code no longer binds (`Z`: the derived tails, the heads it does not read) are
dropped, `p` holds `L`, and `i` sits just above the loop's base environment (its `n`
bottom entries). This file has the environments' lemmas, the expressions' substitution
without `peephole` (`cfx`, which a check compares with `cursorFix`, `eqE`), and the
primitives `cursorize` introduces.
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

deriving instance DecidableEq for Leanto.IR.Lit
deriving instance DecidableEq for Leanto.IR.Prim

/-! ## Equality of expressions without closures -/

mutual
/-- Syntactic equality of expressions with no `lambda` (one is never equal). -/
def eqE : Expr → Expr → Bool
  | .var a, .var b => a == b
  | .lit a, .lit b => decide (a = b)
  | .call f as, .call g bs => decide (f = g) && eqEs as bs
  | .prim o as, .prim o' bs => decide (o = o') && eqEs as bs
  | .apply f as, .apply g bs => eqE f g && eqEs as bs
  | .field e a, .field e' b => eqE e e' && a == b
  | .construct t c as, .construct t' c' bs => decide (t = t') && c == c' && eqFs as bs
  | _, _ => false

def eqEs : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => eqE a b && eqEs as bs
  | _, _ => false

def eqFs : List (String × Expr) → List (String × Expr) → Bool
  | [], [] => true
  | (n, a) :: as, (m, b) :: bs => n == m && eqE a b && eqFs as bs
  | _, _ => false
end

mutual
theorem eqE_sound : ∀ (a b : Expr), eqE a b = true → a = b
  | .var a, .var b, h => by simp only [eqE, beq_iff_eq] at h; rw [h]
  | .lit a, .lit b, h => by simp only [eqE, decide_eq_true_eq] at h; rw [h]
  | .call f as, .call g bs, h => by
    simp only [eqE, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, eqEs_sound as bs h.2]
  | .prim o as, .prim o' bs, h => by
    simp only [eqE, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, eqEs_sound as bs h.2]
  | .apply f as, .apply g bs, h => by
    simp only [eqE, Bool.and_eq_true] at h
    rw [eqE_sound f g h.1, eqEs_sound as bs h.2]
  | .field e a, .field e' b, h => by
    simp only [eqE, Bool.and_eq_true, beq_iff_eq] at h
    rw [eqE_sound e e' h.1, h.2]
  | .construct t c as, .construct t' c' bs, h => by
    simp only [eqE, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [h.1.1, h.1.2, eqFs_sound as bs h.2]
  | .var _, .lit _, h | .var _, .call _ _, h | .var _, .prim _ _, h | .var _, .apply _ _, h
  | .var _, .field _ _, h | .var _, .construct _ _ _, h | .var _, .lambda _ _ _, h
  | .lit _, .var _, h | .lit _, .call _ _, h | .lit _, .prim _ _, h | .lit _, .apply _ _, h
  | .lit _, .field _ _, h | .lit _, .construct _ _ _, h | .lit _, .lambda _ _ _, h
  | .call _ _, .var _, h | .call _ _, .lit _, h | .call _ _, .prim _ _, h
  | .call _ _, .apply _ _, h | .call _ _, .field _ _, h | .call _ _, .construct _ _ _, h
  | .call _ _, .lambda _ _ _, h
  | .prim _ _, .var _, h | .prim _ _, .lit _, h | .prim _ _, .call _ _, h
  | .prim _ _, .apply _ _, h | .prim _ _, .field _ _, h | .prim _ _, .construct _ _ _, h
  | .prim _ _, .lambda _ _ _, h
  | .apply _ _, .var _, h | .apply _ _, .lit _, h | .apply _ _, .call _ _, h
  | .apply _ _, .prim _ _, h | .apply _ _, .field _ _, h | .apply _ _, .construct _ _ _, h
  | .apply _ _, .lambda _ _ _, h
  | .field _ _, .var _, h | .field _ _, .lit _, h | .field _ _, .call _ _, h
  | .field _ _, .prim _ _, h | .field _ _, .apply _ _, h | .field _ _, .construct _ _ _, h
  | .field _ _, .lambda _ _ _, h
  | .construct _ _ _, .var _, h | .construct _ _ _, .lit _, h | .construct _ _ _, .call _ _, h
  | .construct _ _ _, .prim _ _, h | .construct _ _ _, .apply _ _, h
  | .construct _ _ _, .field _ _, h | .construct _ _ _, .lambda _ _ _, h
  | .lambda _ _ _, _, h => by simp [eqE] at h

theorem eqEs_sound : ∀ (as bs : List Expr), eqEs as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [eqEs, Bool.and_eq_true] at h
    rw [eqE_sound a b h.1, eqEs_sound as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [eqEs] at h

theorem eqFs_sound : ∀ (as bs : List (String × Expr)), eqFs as bs = true → as = bs
  | [], [], _ => rfl
  | (n, a) :: as, (m, b) :: bs, h => by
    simp only [eqFs, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, eqE_sound a b h.1.2, eqFs_sound as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [eqFs] at h
end

/-! ## The substitution, without `peephole` -/

section
variable (p i : String) (offs : Std.HashMap String Nat)

/-- What `cursorFix` puts for a variable. -/
def cσ (x : String) : Expr :=
  match offs[x]? with
  | some k => .prim .list_drop [.var p, cursorIdx i k]
  | none => .var x

mutual
/-- `cursorFix` without its `peephole` (the check `eqE` says they agree). -/
def cfx : Expr → Expr
  | .var x => cσ p i offs x
  | .lit l => .lit l
  | .call f as => .call f (cfxs as)
  | .prim op as => .prim op (cfxs as)
  | .apply f as => .apply (cfx f) (cfxs as)
  | .field e f => .field (cfx e) f
  | .construct t c as => .construct t c (cfxF as)
  | .lambda ps r b => .lambda ps r b

def cfxs : List Expr → List Expr
  | [] => []
  | e :: es => cfx e :: cfxs es

def cfxF : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: es => (n, cfx e) :: cfxF es
end

/-- `cursorFix` agrees with `cfx` on `e`. -/
def fixOk (e : Expr) : Bool := eqE (cursorFix p i offs e) (cfx p i offs e)

theorem fixOk_eq {e : Expr} (h : fixOk p i offs e = true) : cursorFix p i offs e = cfx p i offs e :=
  eqE_sound _ _ h

theorem cfxs_length : ∀ (as : List Expr), (cfxs p i offs as).length = as.length
  | [] => rfl
  | _ :: as => by simp [cfxs, cfxs_length as]

end

/-! ## The primitives -/

theorem arms_index_zero (ap : Val → List Val → EvalM Val) :
    evalPrimArms ap .index_zero [] = pure (.nat 0) := by
  unfold evalPrimArms; dsimp only

theorem arms_index_add (ap : Val → List Val → EvalM Val) (a b : Nat) :
    evalPrimArms ap .index_add [.nat a, .nat b] = pure (.nat (a + b)) := by
  unfold evalPrimArms; dsimp only; rfl

theorem arms_list_done (ap : Val → List Val → EvalM Val) (l : List Val) (a : Nat) :
    evalPrimArms ap .list_done [.list l, .nat a] = pure (.bool (decide (l.length ≤ a))) := by
  unfold evalPrimArms; dsimp only; rfl

theorem arms_list_drop (ap : Val → List Val → EvalM Val) (l : List Val) (a : Nat) :
    evalPrimArms ap .list_drop [.list l, .nat a] = pure (.list (l.drop a)) := by
  unfold evalPrimArms; dsimp only; rfl

theorem arms_list_at (ap : Val → List Val → EvalM Val) (l : List Val) (a : Nat) (v : Val)
    (h : l[a]? = some v) : evalPrimArms ap .list_at [.list l, .nat a] = pure v := by
  unfold evalPrimArms; dsimp only
  show (match l[a]? with
    | some v => pure v
    | none => failWith "list_at past the end" : EvalM Val) = pure v
  rw [h]

section
variable {lay : Layouts}

theorem cu_ex_idx {E : Env} (i : String) (k a : Nat) (h : E.lookup i = some (.nat a)) :
    Ex lay (.e E (cursorIdx i k)) (.v (.nat (a + k))) := by
  unfold cursorIdx
  by_cases hk : k = 0
  · subst hk; simp only [beq_self_eq_true, ite_true, Nat.add_zero]; exact Ex.var h (by simp)
  · rw [if_neg (by simpa using hk)]
    exact Ex.prim (by simp [Strict]) (Ex.lcons (Ex.var h (by simp)) (Ex.lcons Ex.lit Ex.lnil))
      (fun ap q s _ => runM_evalPrim_pure ap _ _ _ (arms_index_add ap a k) q s)
      (fun _ => DD.nat _)

theorem cu_ex_drop {E : Env} (p i : String) (k a : Nat) (L : List Val)
    (hp : E.lookup p = some (.list L)) (hi : E.lookup i = some (.nat a)) :
    Ex lay (.e E (.prim .list_drop [.var p, cursorIdx i k])) (.v (.list (L.drop (a + k)))) :=
  Ex.prim (by simp [Strict]) (Ex.lcons (Ex.var hp (by simp)) (Ex.lcons (cu_ex_idx i k a hi) Ex.lnil))
    (fun ap q s _ => runM_evalPrim_pure ap _ _ _ (arms_list_drop ap L (a + k)) q s)
    (fun hd => by
      have := hd _ List.mem_cons_self
      cases this with
      | list _ h => exact DD.list _ (fun v hv => h v (List.mem_of_mem_drop hv)))

theorem cu_ex_done {E : Env} (p i : String) (k a : Nat) (L : List Val)
    (hp : E.lookup p = some (.list L)) (hi : E.lookup i = some (.nat a)) :
    Ex lay (.e E (.prim .list_done [.var p, cursorIdx i k]))
      (.v (.bool (decide (L.length ≤ a + k)))) :=
  Ex.prim (by simp [Strict]) (Ex.lcons (Ex.var hp (by simp)) (Ex.lcons (cu_ex_idx i k a hi) Ex.lnil))
    (fun ap q s _ => runM_evalPrim_pure ap _ _ _ (arms_list_done ap L (a + k)) q s)
    (fun _ => DD.bool _)

theorem cu_ex_at {E : Env} (p i : String) (k a : Nat) (L : List Val) (v : Val)
    (hp : E.lookup p = some (.list L)) (hi : E.lookup i = some (.nat a)) (hv : L[a + k]? = some v) :
    Ex lay (.e E (.prim .list_at [.var p, cursorIdx i k])) (.v v) :=
  Ex.prim (by simp [Strict]) (Ex.lcons (Ex.var hp (by simp)) (Ex.lcons (cu_ex_idx i k a hi) Ex.lnil))
    (fun ap q s _ => runM_evalPrim_pure ap _ _ _ (arms_list_at ap L (a + k) v hv) q s)
    (fun hd => by
      have := hd _ List.mem_cons_self
      cases this with
      | list _ h => exact h v (List.mem_of_getElem? hv))

theorem cu_ex_zero {E : Env} : Ex lay (.e E (.prim .index_zero [])) (.v (.nat 0)) :=
  Ex.prim (by simp [Strict]) Ex.lnil
    (fun ap q s _ => runM_evalPrim_pure ap _ _ _ (arms_index_zero ap) q s)
    (fun _ => DD.nat _)

end

/-! ## The transformed environment -/

section
variable (p i : String) (Z : String → Bool)

/-- The entries the transformed code keeps, `p` holding the whole list `L`. -/
def cuX (L : List Val) (E : Env) : Env :=
  E.filterMap fun q => if Z q.1 then none else some (q.1, if q.1 = p then .list L else q.2)

/-- The transformed environment: `i` holds `k`, just above the `n` bottom entries. -/
def cuF (k : Nat) (L : List Val) (n : Nat) (E : Env) : Env :=
  cuX p Z L (E.take (E.length - n)) ++ (i, .nat k) :: cuX p Z L (E.drop (E.length - n))

theorem cuX_nil (L : List Val) : cuX p Z L [] = [] := rfl

theorem cuX_cons (L : List Val) (x : String) (v : Val) (E : Env) :
    cuX p Z L ((x, v) :: E) =
      if Z x then cuX p Z L E else (x, if x = p then .list L else v) :: cuX p Z L E := by
  unfold cuX; rw [List.filterMap_cons]; by_cases h : Z x = true <;> simp [h]

theorem cuX_append (L : List Val) (A B : Env) : cuX p Z L (A ++ B) = cuX p Z L A ++ cuX p Z L B := by
  unfold cuX; rw [List.filterMap_append]

theorem cu_lookup_append (y : String) : ∀ (A B : Env),
    (A ++ B).lookup y = match A.lookup y with | some v => some v | none => B.lookup y
  | [], B => by simp [List.lookup]
  | (k, w) :: A, B => by
    by_cases h : y = k
    · subst h; simp [List.lookup]
    · rw [List.cons_append, lookup_ne _ _ h, lookup_ne _ _ h]; exact cu_lookup_append y A B

theorem cuX_lookup (L : List Val) {y : String} (hz : Z y = false) (hp : y ≠ p) :
    ∀ (E : Env), (cuX p Z L E).lookup y = E.lookup y
  | [] => rfl
  | (x, v) :: E => by
    rw [cuX_cons]
    by_cases hx : Z x = true
    · rw [if_pos hx]
      have : y ≠ x := fun e => by rw [e, hx] at hz; cases hz
      rw [lookup_ne _ _ this]; exact cuX_lookup L hz hp E
    · rw [if_neg hx]
      by_cases e : y = x
      · subst e; rw [lookup_eq, lookup_eq, if_neg hp]
      · rw [lookup_ne _ _ e, lookup_ne _ _ e]; exact cuX_lookup L hz hp E

theorem cuX_lookup_p (L : List Val) (hz : Z p = false) :
    ∀ (E : Env), p ∈ keys E → (cuX p Z L E).lookup p = some (.list L)
  | [], h => by simp [keys] at h
  | (x, v) :: E, h => by
    rw [cuX_cons]
    by_cases hx : Z x = true
    · rw [if_pos hx]
      have hpx : p ≠ x := fun e => by rw [e, hx] at hz; cases hz
      have : p ∈ keys E := by simp [keys] at h ⊢; rcases h with h | h; exact absurd h hpx; exact h
      exact cuX_lookup_p L hz E this
    · rw [if_neg hx]
      by_cases e : p = x
      · subst e; rw [lookup_eq, if_pos rfl]
      · rw [lookup_ne _ _ e]
        have : p ∈ keys E := by simp [keys] at h ⊢; rcases h with h | h; exact absurd h e; exact h
        exact cuX_lookup_p L hz E this

theorem cuX_keys (L : List Val) {y : String} : ∀ (E : Env), y ∈ keys (cuX p Z L E) → y ∈ keys E
  | [], h => by simp [cuX_nil, keys] at h
  | (x, v) :: E, h => by
    rw [cuX_cons] at h
    split at h
    · simp only [keys, List.map_cons, List.mem_cons]; exact .inr (cuX_keys L E h)
    · simp only [keys, List.map_cons, List.mem_cons] at h ⊢
      rcases h with h | h
      · exact .inl h
      · exact .inr (cuX_keys L E h)

theorem cuX_keys_mem (L : List Val) {y : String} (hz : Z y = false) :
    ∀ (E : Env), y ∈ keys E → y ∈ keys (cuX p Z L E)
  | [], h => by simp [keys] at h
  | (x, v) :: E, h => by
    rw [cuX_cons]
    simp only [keys, List.map_cons, List.mem_cons] at h
    split
    · rename_i hx
      have : y ≠ x := fun e => by rw [e, hx] at hz; cases hz
      exact cuX_keys_mem L hz E (h.resolve_left this)
    · simp only [keys, List.map_cons, List.mem_cons]
      rcases h with h | h
      · exact .inl h
      · exact .inr (cuX_keys_mem L hz E h)

/-- The length of `cuX` depends only on the keys. -/
theorem cuX_length (L L' : List Val) : ∀ (A B : Env), keys A = keys B →
    (cuX p Z L A).length = (cuX p Z L' B).length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [keys] at h
  | (x, v) :: A, (y, w) :: B, h => by
    simp only [keys, List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [cuX_cons, cuX_cons]
    have := cuX_length L L' A B h
    split <;> simp [this]

theorem cuF_append (k : Nat) (L : List Val) (n : Nat) (Y E : Env) (hn : n ≤ E.length) :
    cuF p i Z k L n (Y ++ E) = cuX p Z L Y ++ cuF p i Z k L n E := by
  unfold cuF
  have h1 : (Y ++ E).length - n = Y.length + (E.length - n) := by simp; omega
  rw [h1, List.take_append, List.drop_append, cuX_append]
  · simp only [List.append_assoc]
    rw [show Y.length + (E.length - n) - Y.length = E.length - n by omega,
      List.take_of_length_le (by omega : Y.length ≤ Y.length + (E.length - n)),
      List.drop_eq_nil_of_le (by omega : Y.length ≤ Y.length + (E.length - n)), List.nil_append]

theorem cu_keys_take (m : Nat) {A B : Env} (h : keys A = keys B) : keys (A.take m) = keys (B.take m) := by
  simp only [keys] at h ⊢; rw [List.map_take, List.map_take, h]

theorem cu_keys_drop (m : Nat) {A B : Env} (h : keys A = keys B) : keys (A.drop m) = keys (B.drop m) := by
  simp only [keys] at h ⊢; rw [List.map_drop, List.map_drop, h]

theorem cu_len_keys {A B : Env} (h : keys A = keys B) : A.length = B.length := by
  have := congrArg List.length h; simpa [keys] using this

theorem cuF_length (k k' : Nat) (L L' : List Val) (n : Nat) (A B : Env) (h : keys A = keys B) :
    (cuF p i Z k L n A).length = (cuF p i Z k' L' n B).length := by
  unfold cuF
  rw [cu_len_keys h]
  simp only [List.length_append, List.length_cons]
  rw [cuX_length p Z L L' _ _ (cu_keys_take _ h), cuX_length p Z L L' _ _ (cu_keys_drop _ h)]

theorem cuF_lookup (k : Nat) (L : List Val) (n : Nat) {y : String} (hz : Z y = false) (hp : y ≠ p)
    (hi : y ≠ i) (E : Env) : (cuF p i Z k L n E).lookup y = E.lookup y := by
  unfold cuF
  conv => rhs; rw [← List.take_append_drop (E.length - n) E]
  rw [cu_lookup_append, cu_lookup_append, cuX_lookup p Z L hz hp, lookup_ne _ _ hi,
    cuX_lookup p Z L hz hp]

theorem cuF_lookup_i (k : Nat) (L : List Val) (n : Nat) (E : Env) (hi : i ∉ keys E) :
    (cuF p i Z k L n E).lookup i = some (.nat k) := by
  unfold cuF
  rw [cu_lookup_append]
  have : (cuX p Z L (E.take (E.length - n))).lookup i = none := by
    rw [ren_lookup_none]; intro hm
    exact hi (List.mem_of_mem_take (by simpa [keys] using cuX_keys p Z L _ hm))
  rw [this, lookup_eq]

theorem cuF_lookup_p (k : Nat) (L : List Val) (n : Nat) (hz : Z p = false) (hpi : p ≠ i)
    (E : Env) (hm : p ∈ keys E) : (cuF p i Z k L n E).lookup p = some (.list L) := by
  unfold cuF
  rw [cu_lookup_append]
  have hm' : p ∈ keys (E.take (E.length - n)) ∨ p ∈ keys (E.drop (E.length - n)) := by
    rw [← List.mem_append]; simp only [keys] at hm ⊢
    rw [← List.map_append, List.take_append_drop]; exact hm
  rcases hm' with h | h
  · rw [cuX_lookup_p p Z L hz _ h]
  · cases hA : (cuX p Z L (E.take (E.length - n))).lookup p with
    | some v =>
      have hk : p ∈ keys (cuX p Z L (E.take (E.length - n))) := by
        refine Classical.byContradiction fun hn => ?_
        rw [← ren_lookup_none] at hn; rw [hA] at hn; cases hn
      have := cuX_lookup_p p Z L hz _ (cuX_keys p Z L _ hk)
      rw [hA] at this; exact this
    | none => rw [lookup_ne _ _ hpi, cuX_lookup_p p Z L hz _ h]

theorem cuF_keys_mem (k : Nat) (L : List Val) (n : Nat) {y : String} (hz : Z y = false)
    (E : Env) (hm : y ∈ keys E) : y ∈ keys (cuF p i Z k L n E) := by
  unfold cuF
  have hm' : y ∈ keys (E.take (E.length - n)) ∨ y ∈ keys (E.drop (E.length - n)) := by
    rw [← List.mem_append]; simp only [keys] at hm ⊢
    rw [← List.map_append, List.take_append_drop]; exact hm
  simp only [keys, List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hm' ⊢
  rcases hm' with h | h
  · exact .inl (cuX_keys_mem p Z L hz _ h)
  · exact .inr (.inr (cuX_keys_mem p Z L hz _ h))

end

end Correctness.Passes.UR
