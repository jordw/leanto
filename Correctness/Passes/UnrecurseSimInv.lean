import Correctness.Passes.UnrecurseSiteRun

/-!
# Unrecurse: inverting derivations of the original function

How a derivation of a block, a statement or an expression of the original function
(`ExS`, with its self calls) is made, case by case: the simulation of the loop
(`UnrecurseSim.lean`) reads the original run through these.
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

variable {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop}

theorem si_cons {E : Env} {s : Stmt} {rest : List Stmt} {fl : Flow}
    (h : ExS lay fd C (.b E (s :: rest)) (.fl fl)) :
    (∃ E1, ExS lay fd C (.s E s) (.fl (.next E1)) ∧ ExS lay fd C (.b E1 rest) (.fl fl)) ∨
    (ExS lay fd C (.s E s) (.fl fl) ∧ ∀ e, fl ≠ .next e) := by
  generalize hg : G.b E (s :: rest) = g at h
  generalize ho : O.fl fl = o at h
  cases h with
  | bnext h1 h2 => cases hg; cases ho; exact .inl ⟨_, h1, h2⟩
  | bstop h1 hn => cases hg; cases ho; exact .inr ⟨h1, hn⟩
  | _ => cases hg

theorem si_nil {E : Env} {fl : Flow} (h : ExS lay fd C (.b E []) (.fl fl)) : fl = .next E := by
  generalize hg : G.b E [] = g at h
  generalize ho : O.fl fl = o at h
  cases h <;> cases hg
  cases ho; rfl

theorem si_ret {E : Env} {e : Expr} {fl : Flow} (h : ExS lay fd C (.s E (.return_ e)) (.fl fl)) :
    ∃ x, ExS lay fd C (.e E e) (.v x) ∧ fl = .ret x := by
  generalize hg : G.s E (.return_ e) = g at h
  generalize ho : O.fl fl = o at h
  cases h with
  | ret h1 => cases hg; cases ho; exact ⟨_, h1, rfl⟩
  | _ => cases hg

theorem si_let {E : Env} {n : String} {t : Ty} {e : Expr} {fl : Flow}
    (h : ExS lay fd C (.s E (.let_ n t e)) (.fl fl)) :
    ∃ x, ExS lay fd C (.e E e) (.v x) ∧ fl = .next ((n, coerce t x) :: E) := by
  generalize hg : G.s E (.let_ n t e) = g at h
  generalize ho : O.fl fl = o at h
  cases h with
  | let_ h1 => cases hg; cases ho; exact ⟨_, h1, rfl⟩
  | _ => cases hg

theorem si_var {E : Env} {n : String} {t : Ty} {e : Expr} {fl : Flow}
    (h : ExS lay fd C (.s E (.var_ n t e)) (.fl fl)) :
    ∃ x, ExS lay fd C (.e E e) (.v x) ∧ fl = .next ((n, coerce t x) :: E) := by
  generalize hg : G.s E (.var_ n t e) = g at h
  generalize ho : O.fl fl = o at h
  cases h with
  | var_ h1 => cases hg; cases ho; exact ⟨_, h1, rfl⟩
  | _ => cases hg

theorem si_assign1 {E : Env} {n : String} {e : Expr} {fl : Flow}
    (h : ExS lay fd C (.s E (.assign [(n, e)])) (.fl fl)) :
    ∃ x, ExS lay fd C (.e E e) (.v x) ∧ n ∈ keys E ∧ fl = .next (assignAll E [(n, x)]) := by
  generalize hg : G.s E (.assign [(n, e)]) = g at h
  generalize ho : O.fl fl = o at h
  cases h with
  | @assign _ _ vs h1 hm =>
    cases hg; cases ho
    generalize hg2 : G.f E [(n, e)] = g2 at h1
    generalize ho2 : O.fs vs = o2 at h1
    cases h1 with
    | fcons ha hr =>
      cases hg2; cases ho2
      generalize hg3 : G.f E [] = g3 at hr
      generalize ho3 : O.fs _ = o3 at hr
      cases hr <;> cases hg3
      cases ho3
      exact ⟨_, ha, hm _ List.mem_cons_self, rfl⟩
    | _ => cases hg2
  | _ => cases hg

theorem si_if {E : Env} {x : Expr} {t e : List Stmt} {fl : Flow}
    (h : ExS lay fd C (.s E (.if_ x t e)) (.fl fl)) :
    (∃ fl1, ExS lay fd C (.e E x) (.v (.bool true)) ∧ ExS lay fd C (.b E t) (.fl fl1) ∧
      fl = trimFlow E fl1) ∨
    (∃ fl1, ExS lay fd C (.e E x) (.v (.bool false)) ∧ ExS lay fd C (.b E e) (.fl fl1) ∧
      fl = trimFlow E fl1) := by
  generalize hg : G.s E (.if_ x t e) = g at h
  generalize ho : O.fl fl = o at h
  cases h with
  | if_t h1 h2 => cases hg; cases ho; exact .inl ⟨_, h1, h2, rfl⟩
  | if_f h1 h2 => cases hg; cases ho; exact .inr ⟨_, h1, h2, rfl⟩
  | _ => cases hg

theorem si_match {E : Env} {sc : Expr} {ty : Ty} {arms : List Arm} {d : Option (List Stmt)}
    {fl : Flow} (h : ExS lay fd C (.s E (.match_ sc ty arms d)) (.fl fl)) :
    (∃ v cc c' fs binds body E' fl1, ExS lay fd C (.e E sc) (.v v) ∧ ctorOf v = pure (cc, fs) ∧
      findArm arms cc = some (.mk c' binds body) ∧ bindArms fs binds E = some E' ∧
      ExS lay fd C (.b E' body) (.fl fl1) ∧ fl = trimFlow E fl1) ∨
    (∃ v cc fs b fl1, d = some b ∧ ExS lay fd C (.e E sc) (.v v) ∧ ctorOf v = pure (cc, fs) ∧
      findArm arms cc = none ∧ ExS lay fd C (.b E b) (.fl fl1) ∧ fl = trimFlow E fl1) := by
  generalize hg : G.s E (.match_ sc ty arms d) = g at h
  generalize ho : O.fl fl = o at h
  cases h with
  | match_arm h1 h2 h3 h4 h5 =>
    cases hg; cases ho; exact .inl ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, rfl⟩
  | match_dflt h1 h2 h3 h4 =>
    cases hg; cases ho; exact .inr ⟨_, _, _, _, _, rfl, h1, h2, h3, h4, rfl⟩
  | _ => cases hg

theorem si_var_e {E : Env} {n : String} {v : Val} (h : ExS lay fd C (.e E (.var n)) (.v v)) :
    E.lookup n = some v := by
  generalize hg : G.e E (.var n) = g at h
  generalize ho : O.v v = o at h
  cases h with
  | var h1 _ => cases hg; cases ho; exact h1
  | _ => cases hg

/-- A statement as a one-statement block. -/
theorem si_one {E : Env} {s : Stmt} {fl : Flow} (h : ExS lay fd C (.s E s) (.fl fl)) :
    ExS lay fd C (.b E [s]) (.fl fl) := by
  cases fl with
  | next e => exact ExS.bnext h ExS.bnil
  | ret _ => exact ExS.bstop h (by simp)
  | cont _ => exact ExS.bstop h (by simp)

/-! ## Small facts -/

theorem si_ends_cons {a b : Stmt} (h : endsStmt a = endsStmt b) :
    ∀ rest : List Stmt, ends (a :: rest) = ends (b :: rest)
  | [] => by simp [ends, h]
  | s :: rest => by simp [ends]

theorem si_bindParams_keys : ∀ (ps : List (String × Ty)) (vs : List Val), vs.length = ps.length →
    keys (bindParams ps vs) = ps.map (·.1)
  | [], _, _ => by simp [bindParams, keys]
  | _ :: _, [], h => by simp at h
  | (p, t) :: ps, v :: vs, h => by
    simp only [bindParams, List.zip_cons_cons, List.map_cons, keys] at h ⊢
    have := si_bindParams_keys ps vs (by simpa using h)
    simp only [bindParams, keys] at this
    rw [this]

theorem si_bindParams_lookup : ∀ (ps : List (String × Ty)) (vs : List Val),
    (ps.map (·.1)).Nodup → ∀ (j : Nat) (p : String) (t : Ty) (v : Val), ps[j]? = some (p, t) →
      vs[j]? = some v → (bindParams ps vs).lookup p = some (coerce t v)
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, _, h => by simp at h
  | (p0, t0) :: ps, v0 :: vs, hnd, j, p, t, v, hp, hv => by
    have hnd' := List.nodup_cons.mp hnd
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hp hv
      obtain ⟨rfl, rfl⟩ := hp; subst hv
      simp [bindParams, List.lookup]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hp hv
      have hpP : p ∈ ps.map (·.1) := List.mem_map.mpr ⟨(p, t), List.mem_of_getElem? hp, rfl⟩
      have hne : p ≠ p0 := fun e => hnd'.1 (e ▸ hpP)
      have : (p == p0) = false := beq_false_of_ne hne
      have ih := si_bindParams_lookup ps vs hnd'.2 j p t v hp hv
      simp only [bindParams, List.zip_cons_cons, List.map_cons, List.lookup, this] at ih ⊢
      exact ih

end Correctness.Passes.UR
