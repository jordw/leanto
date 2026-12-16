import Correctness.Eval.TypingPrims

/-!
# Environments and `coerce` at a type

The evaluator's environment against the check's context, at an instance `ρ`
of the type parameters (`CxAt ρ Γ`): a lookup reads a value of the local's
type, an assignment of a value of the type keeps the environment typed, and
a scope's trim drops exactly the locals it added. `coerce t`, applied where
the check accepted a value of `s` for a `t` (`coerceOk`), returns a value of
`t` (`coerce_hasTy`).
-/

namespace Correctness.Eval.Typing

open Leanto.IR Leanto.IR.Eval Leanto.IR.Typing Correctness.Eval

/-- A context at an instance of its type parameters. -/
def CxAt (ρ : String → Ty) (Γ : Cx) : Cx := Γ.map fun p => (p.1, p.2.substF ρ)

theorem CxAt_append (ρ : String → Ty) (Δ Γ : Cx) : CxAt ρ (Δ ++ Γ) = CxAt ρ Δ ++ CxAt ρ Γ :=
  List.map_append ..

theorem CxAt_cons (ρ : String → Ty) (n : String) (t : Ty) (Γ : Cx) :
    CxAt ρ ((n, t) :: Γ) = (n, t.substF ρ) :: CxAt ρ Γ := rfl

theorem CxAt_length (ρ : String → Ty) (Γ : Cx) : (CxAt ρ Γ).length = Γ.length := List.length_map ..

theorem CxAt_lookup (ρ : String → Ty) : ∀ (Γ : Cx) (n : String) (t : Ty),
    Γ.lookup n = some t → (CxAt ρ Γ).lookup n = some (t.substF ρ)
  | [], _, _, h => by cases h
  | (m, u) :: Γ, n, t, h => by
    rw [CxAt_cons]
    simp only [List.lookup] at h ⊢
    cases hm : (n == m)
    · rw [hm] at h; exact CxAt_lookup ρ Γ n t h
    · rw [hm] at h; cases h; rfl

variable {L : Program → Prop} {E : Typing.Env}

theorem EnvTy.length_eq : ∀ {env : List (String × Val)} {Γ : Cx}, EnvTy E env Γ →
    env.length = Γ.length
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => by
    cases h with
    | cons _ h => simp [EnvTy.length_eq h]
    | undef h => simp [EnvTy.length_eq h]

theorem EnvTy.drop : ∀ {env : List (String × Val)} {Γ : Cx}, EnvTy E env Γ →
    ∀ k, EnvTy E (env.drop k) (Γ.drop k)
  | [], _, h, k => by cases h; simp only [List.drop_nil]; exact .nil
  | _ :: _, _, h, 0 => by simpa using h
  | _ :: _, _, h, k + 1 => by
    cases h with
    | cons _ h => exact EnvTy.drop h k
    | undef h => exact EnvTy.drop h k

theorem EnvTy.append : ∀ {a b : List (String × Val)} {A B : Cx}, EnvTy E a A → EnvTy E b B →
    EnvTy E (a ++ b) (A ++ B)
  | [], _, _, _, ha, hb => by cases ha; exact hb
  | _ :: _, _, _, _, ha, hb => by
    cases ha with
    | cons hv h => exact .cons hv (EnvTy.append h hb)
    | undef h => exact .undef (EnvTy.append h hb)

/-- Trimming an environment of `Δ ++ Γ` to the length of one of `Γ` leaves one of `Γ`. -/
theorem EnvTy.trim {e outer : List (String × Val)} {Δ Γ : Cx} (he : EnvTy E e (Δ ++ Γ))
    (ho : EnvTy E outer Γ) : EnvTy E (e.drop (e.length - outer.length)) Γ := by
  have h1 := he.length_eq
  have h2 := ho.length_eq
  have := he.drop Δ.length
  rw [List.drop_left] at this
  rw [h1, h2, List.length_append, Nat.add_sub_cancel]
  exact this

theorem EnvTy.lookup : ∀ {env : List (String × Val)} {Γ : Cx}, EnvTy E env Γ → ∀ {n : String} {t : Ty}
    {v : Val}, Γ.lookup n = some t → env.lookup n = some v → v ≠ .undef → HasTy E v t
  | [], _, h, _, _, _, ht, _, _ => by cases h; cases ht
  | (m, w) :: env, _, h, n, t, v, ht, hv, hu => by
    cases h with
    | @cons _ _ u _ Γ hw h =>
      simp only [List.lookup] at ht hv
      cases hm : (n == m)
      · rw [hm] at ht hv; exact EnvTy.lookup h ht hv hu
      · rw [hm] at ht hv; cases ht; cases hv; exact hw
    | @undef _ u _ Γ h =>
      simp only [List.lookup] at ht hv
      cases hm : (n == m)
      · rw [hm] at ht hv; exact EnvTy.lookup h ht hv hu
      · rw [hm] at hv; cases hv; exact absurd rfl hu

theorem post_lookupVar {env : List (String × Val)} {Γ : Cx} (h : EnvTy E env Γ) {n : String} {t : Ty}
    (ht : Γ.lookup n = some t) : Post L (lookupVar env n) (fun v => HasTy E v t) := by
  unfold lookupVar
  split
  · exact post_failWith _
  · rename_i v hne hv
    exact post_pure (h.lookup ht hv (fun e => hne (e ▸ rfl)))
  · exact post_failWith _

theorem EnvTy.assign_go {n : String} {t : Ty} {v : Val} (hv : HasTy E v t) :
    ∀ {env : List (String × Val)} {Γ : Cx}, EnvTy E env Γ → Γ.lookup n = some t →
      EnvTy E (assignVar.go n v env) Γ
  | [], _, h, ht => by cases h; cases ht
  | (m, w) :: env, _, h, ht => by
    simp only [assignVar.go]
    cases h with
    | @cons _ _ u _ Γ hw h =>
      simp only [List.lookup] at ht
      by_cases hm : m = n
      · subst hm
        simp only [beq_self_eq_true, ↓reduceIte] at ht ⊢
        cases ht
        exact .cons hv h
      · have h1 : (m == n) = false := beq_eq_false_iff_ne.2 hm
        have h2 : (n == m) = false := beq_eq_false_iff_ne.2 (Ne.symm hm)
        rw [h2] at ht
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        exact .cons hw (EnvTy.assign_go hv h ht)
    | @undef _ u _ Γ h =>
      simp only [List.lookup] at ht
      by_cases hm : m = n
      · subst hm
        simp only [beq_self_eq_true, ↓reduceIte] at ht ⊢
        cases ht
        exact .cons hv h
      · have h1 : (m == n) = false := beq_eq_false_iff_ne.2 hm
        have h2 : (n == m) = false := beq_eq_false_iff_ne.2 (Ne.symm hm)
        rw [h2] at ht
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        exact .undef (EnvTy.assign_go hv h ht)

theorem post_assignVar {env : List (String × Val)} {Γ : Cx} (h : EnvTy E env Γ) {n : String} {t : Ty}
    {v : Val} (ht : Γ.lookup n = some t) (hv : HasTy E v t) :
    Post L (assignVar env n v) (fun e => EnvTy E e Γ) := by
  unfold assignVar
  dsimp only
  split
  · exact post_bind_any fun _ => post_pure (h.assign_go hv ht)
  · exact post_pure (h.assign_go hv ht)

/-! ## `coerce` -/

/-- `coerce t` leaves a value of an instance of `t` alone: it converts by `t`'s
outer constructor only, and a value of that constructor is already of that kind. -/
theorem coerce_id {t : Ty} {ρ : String → Ty} {v : Val} (h : HasTy E v (t.substF ρ)) : coerce t v = v := by
  cases t <;> first | (cases v <;> rfl) | (cases h <;> rfl)

theorem sops_of_width {b : Nat} (hb : isWidth b = true) : ∃ o, sops b = some o := by
  unfold isWidth at hb
  simp only [Bool.or_eq_true, beq_iff_eq] at hb
  rcases hb with ((rfl | rfl) | rfl) | rfl <;> exact ⟨_, rfl⟩

theorem hasTy_coerceSint {b : Nat} (hb : isWidth b = true) (i : Int) :
    HasTy E (.sint b ((sops b).map (·.ofInt i) |>.getD 0)) (.sint b) := by
  obtain ⟨o, ho⟩ := sops_of_width hb
  rw [ho]
  exact .sint b _ hb ((sops_ranged ho).2.ofInt i)

/-- `coerce t` on a value of `s`, where the check accepted an `s` for a `t`
(under `σ`): a value of `t`'s instance. -/
theorem coerce_hasTy {σ : List (String × Ty)} {s t : Ty} {ρ : String → Ty} {v : Val}
    (hc : coerceOk σ s t = true) (h : HasTy E v (s.substF ρ)) :
    HasTy E (coerce t v) ((t.subst σ).substF ρ) := by
  unfold coerceOk at hc
  simp only [Bool.or_eq_true] at hc
  rcases hc with heq | hm
  · obtain rfl := Ty.eq_of_eqb heq
    have e : (t.subst σ).substF ρ = t.substF (fun n => (lookupSub σ n).substF ρ) := by
      rw [Ty.subst_eq, Ty.substF_substF]
    rw [coerce_id (e ▸ h)]
    exact h
  · split at hm
    · rename_i b
      cases h with
      | nat n => exact .uint b _ hm (Nat.mod_lt _ (Nat.two_pow_pos b))
    · rename_i b
      cases h with
      | nat n => exact hasTy_coerceSint hm _
    · rename_i b
      cases h with
      | int i => exact hasTy_coerceSint hm _
    · rename_i u w
      obtain rfl := Ty.eq_of_eqb hm
      cases h with
      | list hx => exact hasTy_array_ofList hx
    · rename_i u w
      obtain rfl := Ty.eq_of_eqb hm
      cases h with
      | array hx => exact .list hx
    · cases hm

theorem coerce_hasTy_nil {s t : Ty} {ρ : String → Ty} {v : Val} (hc : coerceOk [] s t = true)
    (h : HasTy E v (s.substF ρ)) : HasTy E (coerce t v) (t.substF ρ) := by
  have := coerce_hasTy hc h
  rwa [Ty.subst_nil] at this

end Correctness.Eval.Typing
