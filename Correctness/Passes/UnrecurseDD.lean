import Correctness.Passes.UnrecurseSelf

/-!
# Unrecurse: no `undef` comes out of a derivation

From an environment whose values are `DD` or `undef` (a `declare`d name not yet assigned),
every value a derivation computes is `DD` (`undef` is never read: `Ex.var` refuses it), and
the environments it leaves are again `DD` or `undef`. Calls of the function itself return
`DD` values when their bodies do (`rec_dd`).
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

/-- Every value is `DD` or `undef`. -/
def EnvDU (E : Env) : Prop := ∀ p ∈ E, DD p.2 ∨ p.2 = .undef

/-! ## Helpers -/

private def ddv_P0 : Program := { fns := {} }
private def ddv_S0 : EvalState := { fuel := 0 }

theorem ddv_run {α : Type} {m : EvalM α} {w : α} (h : m = pure w) :
    runM m ddv_P0 ddv_S0 = .ok (w, ddv_S0) := by
  subst h; rfl

theorem ddv_lookup_mem {α : Type} : ∀ {l : List (String × α)} {k : String} {v : α},
    l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: l, k, v, h => by
    by_cases e : k = a
    · subst e; simp [List.lookup] at h; subst h; simp
    · have : (k == a) = false := beq_false_of_ne e
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ddv_lookup_mem h)

theorem ddv_fieldOf {v w : Val} {f : String} (hv : DD v) (h : fieldOf v f = pure w) : DD w := by
  have r := ddv_run h
  rw [fieldOf.eq_def] at r
  split at r
  · rename_i fs _
    split at r
    · rename_i w' hw
      cases r
      cases hv with
      | rec_ _ _ _ h => exact h _ (ddv_lookup_mem hw)
    · cases r
  · cases r; cases hv; assumption
  · cases r; cases hv; assumption
  · cases r; exact hv
  · cases r; exact hv
  · cases r

theorem ddv_ctorOf {v : Val} {c : String} {fs : List (String × Val)} (hv : DD v)
    (h : ctorOf v = pure (c, fs)) : ∀ p ∈ fs, DD p.2 := by
  have r := ddv_run h
  rw [ctorOf.eq_def] at r
  split at r <;> cases r <;> cases hv <;> simp_all <;> first | assumption | (constructor; simp_all)

theorem ddv_litVal (l : Lit) : DD (litVal l) := by
  cases l <;> constructor

theorem ddv_cons {E : Env} {n : String} {x : Val} (hx : DD x ∨ x = .undef) (hE : EnvDU E) :
    EnvDU ((n, x) :: E) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hx
  · exact hE p hp

theorem ddv_drop {E : Env} (k : Nat) (hE : EnvDU E) : EnvDU (E.drop k) :=
  fun p hp => hE p (List.mem_of_mem_drop hp)

theorem ddv_lookup {E : Env} {n : String} {v : Val} (hE : EnvDU E) (h : E.lookup n = some v) :
    DD v ∨ v = .undef := hE _ (ddv_lookup_mem h)

theorem ddv_assignGo (n : String) {v : Val} (hv : DD v) :
    ∀ {E : Env}, EnvDU E → EnvDU (assignVar.go n v E)
  | [], _ => by rw [assignGo_nil]; intro p hp; simp at hp
  | (k, w) :: rest, hE => by
    rw [assignGo_cons]
    have hr : EnvDU rest := fun p hp => hE p (List.mem_cons_of_mem _ hp)
    split
    · exact ddv_cons (.inl hv) hr
    · exact ddv_cons (hE _ List.mem_cons_self) (ddv_assignGo n hv hr)

theorem ddv_assignAll : ∀ (vs : List (String × Val)) {E : Env}, EnvDU E → (∀ p ∈ vs, DD p.2) →
    EnvDU (assignAll E vs)
  | [], _, hE, _ => hE
  | nv :: vs, E, hE, hvs => by
    have : assignAll E (nv :: vs) = assignAll (assignVar.go nv.1 nv.2 E) vs := rfl
    rw [this]
    exact ddv_assignAll vs (ddv_assignGo _ (hvs _ List.mem_cons_self) hE)
      (fun p hp => hvs p (List.mem_cons_of_mem _ hp))

theorem ddv_bindArms (fs : List (String × Val)) (hfs : ∀ p ∈ fs, DD p.2) :
    ∀ (bs : List (String × String)) {E E' : Env}, EnvDU E → bindArms fs bs E = some E' → EnvDU E'
  | [], E, E', hE, h => by simp [bindArms] at h; subst h; exact hE
  | (f, l) :: bs, E, E', hE, h => by
    simp only [bindArms] at h
    split at h
    · rename_i v hv
      exact ddv_bindArms fs hfs bs (ddv_cons (.inl (hfs _ (ddv_lookup_mem hv))) hE) h
    · cases h

theorem ddv_bindParams : ∀ (ps : List (String × Ty)) (vs : List Val), (∀ x ∈ vs, DD x) →
    EnvDU (bindParams ps vs)
  | [], _, _ => by intro p hp; simp [bindParams] at hp
  | _ :: _, [], _ => by intro p hp; simp [bindParams] at hp
  | (n, t) :: ps, v :: vs, h => by
    have : bindParams ((n, t) :: ps) (v :: vs) = (n, coerce t v) :: bindParams ps vs := rfl
    rw [this]
    exact ddv_cons (.inl (coerce_DD t v (h v List.mem_cons_self)))
      (ddv_bindParams ps vs (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- What a derivation keeps: `DD` values from `EnvDU` environments. -/
def DDMot : G → O → Prop
  | .e E _, .v v => EnvDU E → DD v
  | .l E _, .vs vs => EnvDU E → ∀ v ∈ vs, DD v
  | .f E _, .fs vs => EnvDU E → ∀ p ∈ vs, DD p.2
  | .s E _, .fl fl | .b E _, .fl fl | .lp E _, .fl fl => EnvDU E →
      match fl with
      | .ret v => DD v
      | .next E' | .cont E' => EnvDU E'
  | _, _ => True

theorem ddv_trim {fl : Flow} (E0 : Env)
    (h : match fl with | .ret v => DD v | .next E' | .cont E' => EnvDU E') :
    match trimFlow E0 fl with | .ret v => DD v | .next E' | .cont E' => EnvDU E' := by
  cases fl <;> simp only [trimFlow] at h ⊢ <;> first | exact h | exact ddv_drop _ h

theorem exs_dd {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop}
    (hC : ∀ vs w, C vs w → (∀ x ∈ vs, DD x) → DD w) {g : G} {o : O}
    (h : ExS lay fd C g o) : DDMot g o := by
  induction h with
  | var h1 h2 => intro hE; exact (ddv_lookup hE h1).resolve_right h2
  | lit => intro _; exact ddv_litVal _
  | prim _ _ _ hd ih => intro hE; exact hd (ih hE)
  | and_t _ _ _ i2 => exact i2
  | and_f _ i => exact i
  | or_t _ i => exact i
  | or_f _ _ _ i2 => exact i2
  | field _ hf i => intro hE; exact ddv_fieldOf (i hE) hf
  | construct _ i => intro hE; exact .rec_ _ _ _ (i hE)
  | lnil => intro _ v hv; simp at hv
  | lcons _ _ i1 i2 =>
    intro hE v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact i1 hE
    · exact i2 hE v hv
  | fnil => intro _ p hp; simp at hp
  | fcons _ _ i1 i2 =>
    intro hE p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact i1 hE
    · exact i2 hE p hp
  | let_ _ i => intro hE; exact ddv_cons (.inl (coerce_DD _ _ (i hE))) hE
  | var_ _ i => intro hE; exact ddv_cons (.inl (coerce_DD _ _ (i hE))) hE
  | declare => intro hE; exact ddv_cons (.inr rfl) hE
  | assign _ _ i => intro hE; exact ddv_assignAll _ hE (i hE)
  | if_t _ _ _ i2 => intro hE; exact ddv_trim _ (i2 hE)
  | if_f _ _ _ i2 => intro hE; exact ddv_trim _ (i2 hE)
  | match_arm _ hc _ hb _ i1 i2 =>
    intro hE
    exact ddv_trim _ (i2 (ddv_bindArms _ (ddv_ctorOf (i1 hE) hc) _ hE hb))
  | match_dflt _ _ _ _ _ i2 => intro hE; exact ddv_trim _ (i2 hE)
  | loop _ i => exact i
  | cont => intro hE; exact hE
  | ret _ i => intro hE; exact i hE
  | bnil => intro hE; exact hE
  | bnext _ _ i1 i2 => intro hE; exact i2 (i1 hE)
  | bstop _ _ i => exact i
  | @lp_ret E0 _ _ _ _ ht i =>
    intro hE
    have := ddv_trim E0 (i hE)
    rw [ht] at this
    exact this
  | @lp_next E0 _ _ _ _ _ ht _ i1 i2 =>
    intro hE
    apply i2
    have := ddv_trim E0 (i1 hE)
    rcases ht with ht | ht <;> rw [ht] at this <;> exact this
  | call _ _ _ hc i => intro hE; exact coerce_DD _ _ (hC _ _ hc (i hE))

theorem ex_dd {lay : Layouts} {g : G} {o : O} (h : Ex lay g o) : DDMot g o := by
  exact exs_dd (fd := default) (C := fun _ _ => False) (fun _ _ h _ => h.elim) (exs_of_ex h)

theorem rec_dd {lay : Layouts} {fd : FnDecl} :
    ∀ n vs w, Rec lay fd n vs w → (∀ x ∈ vs, DD x) → DD w := by
  intro n
  induction n with
  | zero => intro _ _ h; exact h.elim
  | succ n ih =>
    intro vs w h hvs
    exact exs_dd (fun vs w hc hx => ih vs w hc hx) h (ddv_bindParams _ _ hvs)

end Correctness.Passes.UR
