import Correctness.Passes.UnrecurseSimInv
import Correctness.Target.TS.IRInv

/-!
# Unrecurse: values the parameters' and the saved variables' types leave alone

A call binds its parameters with `coerce` (a list given an array becomes a list, a `Nat`
given to a `UInt64` parameter wraps); the loop `unrecurse` writes assigns the arguments as
they are, and its unwinding pops each saved variable with `let`, which coerces again. The
two agree when the values are ones the coercion leaves alone. This file gives a decidable
check on the function's body and an invariant of the original's environments that make it
so:

* `LV` are names whose values are always lists (list parameters, the tail a `cons` arm
  binds when matching one of them, a `let` of `[]` or of `list_take` of one);
* `SL` pairs a name with a type whose coercion leaves its values alone (a parameter at its
  type, a `let` at its declared type, a name of `LV` at a list type, any name at a type
  `coerce` does not change).

`Inv LV SL E` holds of every environment of the original's derivation (`exs_inv`) when the
body passes `invOkB`. A self call whose arguments pass `argsOk` then has arguments its
parameters' coercions leave alone (`args_sem`), so binding and assigning them agree.
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

/-! ## Types and the coercion -/

/-- The types on which `coerce` is the identity. -/
def coerceIdTy : Ty → Bool
  | .list _ | .array _ | .uint _ | .sint _ => false
  | _ => true

theorem coerceIdTy_eq {t : Ty} (h : coerceIdTy t = true) (v : Val) : coerce t v = v := by
  cases t <;> simp [coerceIdTy] at h <;> rfl

def isListTy : Ty → Bool
  | .list _ => true
  | _ => false

def notArrTy : Ty → Bool
  | .array _ => false
  | _ => true

/-- What `coerce` does with a type depends only on this. -/
def cls : Ty → Nat × Nat
  | .list _ => (1, 0)
  | .array _ => (2, 0)
  | .uint b => (3, b)
  | .sint b => (4, b)
  | _ => (0, 0)

theorem cls_zero {t : Ty} (h : cls t = (0, 0)) : coerceIdTy t = true := by
  cases t <;> simp [cls, coerceIdTy] at h ⊢

theorem cls_coerce {t t' : Ty} (h : cls t' = cls t) (v : Val) : coerce t' v = coerce t v := by
  by_cases h0 : cls t = (0, 0)
  · rw [coerceIdTy_eq (cls_zero (h.trans h0)), coerceIdTy_eq (cls_zero h0)]
  · cases t <;> simp [cls] at h0 <;> cases t' <;> simp [cls] at h <;> (try subst h) <;>
      cases v <;> rfl

theorem coerce_list_list {t : Ty} (ht : isListTy t = true) (xs : List Val) :
    coerce t (.list xs) = .list xs := by
  cases t <;> simp [isListTy] at ht; rfl

theorem coerce_notArr_list {t : Ty} (ht : notArrTy t = true) (xs : List Val) :
    coerce t (.list xs) = .list xs := by
  cases t <;> simp [notArrTy] at ht <;> rfl

/-! ## The invariant -/

/-- Every binding of `E`: a name of `LV` holds a list, a name paired in `SL` with a type
holds a value that type's coercion leaves alone. -/
def Inv (LV : List String) (SL : List (String × Ty)) (E : Env) : Prop :=
  ∀ p ∈ E, (p.1 ∈ LV → ∃ xs, p.2 = .list xs) ∧ (∀ t, (p.1, t) ∈ SL → coerce t p.2 = p.2)

/-- A name `n` at type `t` is left alone by `t`'s coercion. -/
def stableAt (LV : List String) (t : Ty) (n : String) : Bool :=
  coerceIdTy t || (isListTy t && LV.contains n)

/-- Expressions whose values are lists. -/
def listy (LV : List String) : Expr → Bool
  | .var y => LV.contains y
  | .prim op as => match op, as with
    | .list_nil, [] => true
    | .list_take, [_, .var y] => LV.contains y
    | _, _ => false
  | _ => false

/-- A `let n : t := e` or `var n : t := e` keeps the invariant. -/
def bindOk (LV : List String) (SL : List (String × Ty)) (n : String) (t : Ty) (e : Expr) : Bool :=
  (!LV.contains n || (listy LV e && notArrTy t)) &&
  SL.all (fun q => q.1 != n || cls q.2 == cls t || stableAt LV q.2 n)

/-- The names a `match` arm binds keep the invariant. -/
def armOk (LV : List String) (SL : List (String × Ty)) (sc : Expr) (bs : List (String × String)) : Bool :=
  bs.all fun b =>
    (!LV.contains b.2 || (b.1 == "tail" && match sc with | .var y => LV.contains y | _ => false)) &&
    SL.all (fun q => q.1 != b.2 || stableAt LV q.2 b.2)

/-- Names the invariant says nothing of (`declare`d or assigned). -/
def freeOk (LV : List String) (SL : List (String × Ty)) (n : String) : Bool :=
  !LV.contains n && SL.all (fun q => q.1 != n)

mutual
def invOkB (LV : List String) (SL : List (String × Ty)) : List Stmt → Bool
  | [] => true
  | s :: r => invOkS LV SL s && invOkB LV SL r

def invOkS (LV : List String) (SL : List (String × Ty)) : Stmt → Bool
  | .let_ n t e => bindOk LV SL n t e
  | .var_ n t e => bindOk LV SL n t e
  | .declare n _ => freeOk LV SL n
  | .assign ts => ts.all (fun q => freeOk LV SL q.1)
  | .if_ _ t e => invOkB LV SL t && invOkB LV SL e
  | .match_ sc _ arms d => invOkArms LV SL sc arms && (match d with | some b => invOkB LV SL b | none => true)
  | .loop b => invOkB LV SL b
  | _ => true

def invOkArms (LV : List String) (SL : List (String × Ty)) (sc : Expr) : List Arm → Bool
  | [] => true
  | .mk _ bs b :: arms => armOk LV SL sc bs && invOkB LV SL b && invOkArms LV SL sc arms
end

section
variable {LV : List String} {SL : List (String × Ty)}

theorem inv_cons {E : Env} {n : String} {v : Val} (hE : Inv LV SL E)
    (h1 : n ∈ LV → ∃ xs, v = .list xs) (h2 : ∀ t, (n, t) ∈ SL → coerce t v = v) :
    Inv LV SL ((n, v) :: E) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨h1, h2⟩
  · exact hE p hp

theorem inv_drop {E : Env} (k : Nat) (hE : Inv LV SL E) : Inv LV SL (E.drop k) :=
  fun p hp => hE p (List.mem_of_mem_drop hp)

theorem inv_lookup {E : Env} {n : String} {v : Val} (hE : Inv LV SL E) (h : E.lookup n = some v) :
    (n ∈ LV → ∃ xs, v = .list xs) ∧ (∀ t, (n, t) ∈ SL → coerce t v = v) :=
  hE _ (ddv_lookup_mem h)

theorem stable_val {t : Ty} {n : String} {v : Val} (hs : stableAt LV t n = true)
    (hl : n ∈ LV → ∃ xs, v = .list xs) : coerce t v = v := by
  simp only [stableAt, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hs
  rcases hs with hs | ⟨ht, hn⟩
  · exact coerceIdTy_eq hs v
  · obtain ⟨xs, rfl⟩ := hl hn
    exact coerce_list_list ht xs

theorem free_of {n : String} (h : freeOk LV SL n = true) : n ∉ LV ∧ ∀ t, (n, t) ∉ SL := by
  simp only [freeOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, bne_iff_ne,
    ne_eq] at h
  refine ⟨fun hm => ?_, fun t hm => h.2 _ hm rfl⟩
  rw [List.contains_iff_mem.mpr hm] at h
  exact Bool.noConfusion h.1

theorem inv_assignGo (n : String) (v : Val) (hn : freeOk LV SL n = true) :
    ∀ {E : Env}, Inv LV SL E → Inv LV SL (assignVar.go n v E)
  | [], _ => by rw [assignGo_nil]; intro p hp; simp at hp
  | (k, w) :: rest, hE => by
    rw [assignGo_cons]
    have hr : Inv LV SL rest := fun p hp => hE p (List.mem_cons_of_mem _ hp)
    obtain ⟨h1, h2⟩ := free_of hn
    split
    · rename_i hk
      have hk' : k = n := by simpa using hk
      subst hk'
      exact inv_cons hr (fun h => (h1 h).elim) (fun t ht => (h2 t ht).elim)
    · exact inv_cons (inv_assignGo n v hn hr) (hE _ List.mem_cons_self).1 (hE _ List.mem_cons_self).2

theorem inv_assignAll : ∀ (vs : List (String × Val)) {E : Env}, Inv LV SL E →
    (∀ p ∈ vs, freeOk LV SL p.1 = true) → Inv LV SL (assignAll E vs)
  | [], _, hE, _ => hE
  | nv :: vs, E, hE, hvs => by
    have : assignAll E (nv :: vs) = assignAll (assignVar.go nv.1 nv.2 E) vs := rfl
    rw [this]
    exact inv_assignAll vs (inv_assignGo _ _ (hvs _ List.mem_cons_self) hE)
      (fun p hp => hvs p (List.mem_cons_of_mem _ hp))

theorem inv_bindArms (fs : List (String × Val)) : ∀ (bs : List (String × String)) {E E' : Env},
    Inv LV SL E → (∀ b ∈ bs, ∀ w, fs.lookup b.1 = some w →
      (b.2 ∈ LV → ∃ xs, w = .list xs) ∧ (∀ t, (b.2, t) ∈ SL → coerce t w = w)) →
    bindArms fs bs E = some E' → Inv LV SL E'
  | [], E, E', hE, _, h => by simp [bindArms] at h; subst h; exact hE
  | (f, l) :: bs, E, E', hE, hb, h => by
    simp only [bindArms] at h
    split at h
    · rename_i w hw
      obtain ⟨h1, h2⟩ := hb _ List.mem_cons_self w hw
      exact inv_bindArms fs bs (inv_cons hE h1 h2) (fun b hb' => hb b (List.mem_cons_of_mem _ hb')) h
    · cases h

/-! ## Values of list expressions -/

private def ci_P (lay : Layouts) : Program := { fns := {}, layouts := lay }
private def ci_S : EvalState := { fuel := 0 }

theorem ci_prim {lay : Layouts} {op : Prim} {xs : List Val} {x : Val} (h : PrimV lay op xs x) :
    runM (evalPrimArms (fun _ _ => pure .unit) op xs) (ci_P lay) ci_S = .ok (x, ci_S) :=
  evalPrim_ok _ _ _ _ _ _ _ (h _ (ci_P lay) ci_S rfl)

theorem ci_list_nil {lay : Layouts} {x : Val} (h : PrimV lay .list_nil [] x) : x = .list [] := by
  have r := ci_prim h
  unfold evalPrimArms at r
  cases r; rfl

theorem ci_list_take {lay : Layouts} {a : Val} {l : List Val} {x : Val}
    (h : PrimV lay .list_take [a, .list l] x) : ∃ xs, x = .list xs := by
  have r := ci_prim h
  unfold evalPrimArms at r; dsimp only at r
  obtain ⟨⟨ys, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ r
  simp only [seqOf] at h1
  cases h1
  obtain ⟨n, s2, _, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
  cases h3
  exact ⟨_, rfl⟩

theorem ci_lcons_inv {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop} {E : Env} {a : Expr}
    {as : List Expr} {xs : List Val} (h : ExS lay fd C (.l E (a :: as)) (.vs xs)) :
    ∃ x xs', xs = x :: xs' ∧ ExS lay fd C (.e E a) (.v x) ∧ ExS lay fd C (.l E as) (.vs xs') := by
  generalize hg : G.l E (a :: as) = g at h
  generalize ho : O.vs xs = o at h
  cases h with
  | lcons h1 h2 => cases hg; cases ho; exact ⟨_, _, rfl, h1, h2⟩
  | _ => cases hg

theorem ci_lnil_inv {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop} {E : Env}
    {xs : List Val} (h : ExS lay fd C (.l E []) (.vs xs)) : xs = [] := by
  generalize hg : G.l E [] = g at h
  generalize ho : O.vs xs = o at h
  cases h with
  | lnil => cases ho; rfl
  | _ => cases hg

theorem ci_prim_inv {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop} {E : Env} {op : Prim}
    {as : List Expr} {x : Val} (h : ExS lay fd C (.e E (.prim op as)) (.v x))
    (hop : op ≠ .bool_and ∧ op ≠ .bool_or) :
    ∃ xs, ExS lay fd C (.l E as) (.vs xs) ∧ PrimV lay op xs x := by
  generalize hg : G.e E (.prim op as) = g at h
  generalize ho : O.v x = o at h
  cases h with
  | prim _ h2 h3 _ => cases hg; cases ho; exact ⟨_, h2, h3⟩
  | and_t => cases hg; exact (hop.1 rfl).elim
  | and_f => cases hg; exact (hop.1 rfl).elim
  | or_t => cases hg; exact (hop.2 rfl).elim
  | or_f => cases hg; exact (hop.2 rfl).elim
  | _ => cases hg

theorem inv_listy {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop} {E : Env} {e : Expr}
    {v : Val} (h : ExS lay fd C (.e E e) (.v v)) (hE : Inv LV SL E) (hl : listy LV e = true) :
    ∃ xs, v = .list xs := by
  cases e with
  | var y =>
    simp only [listy, List.contains_iff_mem] at hl
    exact (inv_lookup hE (si_var_e h)).1 hl
  | prim op as =>
    simp only [listy] at hl
    split at hl
    · obtain ⟨xs, hxs, hp⟩ := ci_prim_inv h ⟨by decide, by decide⟩
      rw [ci_lnil_inv hxs] at hp
      exact ⟨_, ci_list_nil hp⟩
    · rename_i a y
      obtain ⟨xs, hxs, hp⟩ := ci_prim_inv h ⟨by decide, by decide⟩
      obtain ⟨xa, xs1, rfl, _, h2⟩ := ci_lcons_inv hxs
      obtain ⟨xb, xs2, rfl, h3, h4⟩ := ci_lcons_inv h2
      rw [ci_lnil_inv h4] at hp
      simp only [List.contains_iff_mem] at hl
      obtain ⟨l, rfl⟩ := (inv_lookup hE (si_var_e h3)).1 hl
      exact ci_list_take hp
    · cases hl
  | _ => simp [listy] at hl

/-! ## The invariant through a derivation -/

def FlInv (LV : List String) (SL : List (String × Ty)) : Flow → Prop
  | .ret _ => True
  | .next E' | .cont E' => Inv LV SL E'

def InvMot (LV : List String) (SL : List (String × Ty)) : G → O → Prop
  | .s E s, .fl fl => Inv LV SL E → invOkS LV SL s = true → FlInv LV SL fl
  | .b E bl, .fl fl => Inv LV SL E → invOkB LV SL bl = true → FlInv LV SL fl
  | .lp E b, .fl fl => Inv LV SL E → invOkB LV SL b = true → FlInv LV SL fl
  | _, _ => True

theorem inv_trim {fl : Flow} (E0 : Env) (h : FlInv LV SL fl) : FlInv LV SL (trimFlow E0 fl) := by
  cases fl <;> simp only [trimFlow, FlInv] at h ⊢ <;> first | trivial | exact inv_drop _ h

theorem ci_fnames {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop} {E : Env} :
    ∀ {ts : List (String × Expr)} {vs : List (String × Val)}, ExS lay fd C (.f E ts) (.fs vs) →
      vs.map (·.1) = ts.map (·.1)
  | [], vs, h => by
    generalize hg : G.f E [] = g at h
    generalize ho : O.fs vs = o at h
    cases h with
    | fnil => cases ho; rfl
    | _ => cases hg
  | (n, a) :: ts, vs, h => by
    generalize hg : G.f E ((n, a) :: ts) = g at h
    generalize ho : O.fs vs = o at h
    cases h with
    | fcons _ h2 => cases hg; cases ho; simp [ci_fnames h2]
    | _ => cases hg

theorem ci_arm_ok {sc : Expr} {c c' : String} {bs : List (String × String)} {b : List Stmt} :
    ∀ {arms : List Arm}, invOkArms LV SL sc arms = true → findArm arms c = some (.mk c' bs b) →
      armOk LV SL sc bs = true ∧ invOkB LV SL b = true
  | [], _, h => by simp [findArm] at h
  | .mk k bs0 b0 :: arms, hl, hf => by
    simp only [invOkArms, Bool.and_eq_true] at hl
    simp only [findArm, List.find?_cons] at hf
    split at hf
    · cases hf; exact ⟨hl.1.1, hl.1.2⟩
    · exact ci_arm_ok hl.2 hf

theorem ci_ctor_list {l : List Val} {c : String} {fs : List (String × Val)}
    (h : ctorOf (.list l) = pure (c, fs)) : ∀ w, fs.lookup "tail" = some w → ∃ xs, w = .list xs := by
  have r : runM (ctorOf (.list l)) (ci_P {}) ci_S = .ok ((c, fs), ci_S) := by rw [h]; rfl
  intro w hw
  cases l with
  | nil =>
    have e : runM (ctorOf (.list [])) (ci_P {}) ci_S = .ok (("nil", []), ci_S) := rfl
    rw [e] at r
    injection r with r1
    injection r1 with r2
    injection r2 with _ hfs
    subst hfs
    simp at hw
  | cons a t =>
    have e : runM (ctorOf (.list (a :: t))) (ci_P {}) ci_S =
        .ok (("cons", [("head", a), ("tail", .list t)]), ci_S) := rfl
    rw [e] at r
    injection r with r1
    injection r1 with r2
    injection r2 with _ hfs
    subst hfs
    simp [List.lookup] at hw
    exact ⟨t, hw.symm⟩


theorem ci_match_ok {sc : Expr} {ty : Ty} {arms : List Arm} {d : Option (List Stmt)}
    (h : invOkS LV SL (.match_ sc ty arms d) = true) :
    invOkArms LV SL sc arms = true ∧ ∀ b, d = some b → invOkB LV SL b = true := by
  cases d with
  | none => exact ⟨by simpa [invOkS] using h, fun _ h => by cases h⟩
  | some b =>
    have h' : invOkArms LV SL sc arms = true ∧ invOkB LV SL b = true := by simpa [invOkS] using h
    exact ⟨h'.1, fun b' hb => by cases hb; exact h'.2⟩

theorem inv_bind {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop} {E : Env} {n : String}
    {t : Ty} {e : Expr} {x : Val} (hE : Inv LV SL E) (hok : bindOk LV SL n t e = true)
    (h1 : ExS lay fd C (.e E e) (.v x)) : Inv LV SL ((n, coerce t x) :: E) := by
  simp only [bindOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at hok
  have hlv : n ∈ LV → ∃ xs, coerce t x = .list xs := by
    intro hn
    rcases hok.1 with h | ⟨hl, ha⟩
    · rw [List.contains_iff_mem.mpr hn] at h; cases h
    · obtain ⟨xs, rfl⟩ := inv_listy h1 hE hl
      exact ⟨xs, coerce_notArr_list ha xs⟩
  refine inv_cons hE hlv (fun t' ht' => ?_)
  rcases hok.2 _ ht' with (h | h) | h
  · simp at h
  · rw [cls_coerce (by simpa using h)]; exact coerce_idem t x
  · exact stable_val h hlv

theorem exs_inv {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop} {g : G} {o : O}
    (h : ExS lay fd C g o) : InvMot LV SL g o := by
  induction h with
  | var => trivial
  | lit => trivial
  | prim => trivial
  | and_t => trivial
  | and_f => trivial
  | or_t => trivial
  | or_f => trivial
  | field => trivial
  | construct => trivial
  | lnil => trivial
  | lcons => trivial
  | fnil => trivial
  | fcons => trivial
  | call => trivial
  | let_ h1 _ => intro hE hok; exact inv_bind hE hok h1
  | var_ h1 _ => intro hE hok; exact inv_bind hE hok h1
  | declare =>
    intro hE hok
    obtain ⟨h1, h2⟩ := free_of hok
    exact inv_cons hE (fun h => (h1 h).elim) (fun t ht => (h2 t ht).elim)
  | @assign E ts vs h1 _ _ =>
    intro hE hok
    simp only [invOkS, List.all_eq_true] at hok
    refine inv_assignAll vs hE (fun p hp => ?_)
    have : p.1 ∈ ts.map (·.1) := by rw [← ci_fnames h1]; exact List.mem_map_of_mem hp
    obtain ⟨q, hq, he⟩ := List.mem_map.mp this
    rw [← he]; exact hok q hq
  | if_t _ _ _ ih2 =>
    intro hE hok
    simp only [invOkS, Bool.and_eq_true] at hok
    exact inv_trim _ (ih2 hE hok.1)
  | if_f _ _ _ ih2 =>
    intro hE hok
    simp only [invOkS, Bool.and_eq_true] at hok
    exact inv_trim _ (ih2 hE hok.2)
  | @match_arm E sc ty arms d v c c' fs binds body E' fl h1 hc hf hb _ _ ih2 =>
    intro hE hok
    obtain ⟨ha, hbo⟩ := ci_arm_ok (ci_match_ok hok).1 hf
    refine inv_trim _ (ih2 (inv_bindArms fs binds hE (fun b hbm w hw => ?_) hb) hbo)
    simp only [armOk, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at ha
    obtain ⟨hA, hB⟩ := ha b hbm
    have hlv : b.2 ∈ LV → ∃ xs, w = .list xs := by
      intro hn
      rcases hA with h | ⟨h3, h4⟩
      · rw [List.contains_iff_mem.mpr hn] at h; cases h
      · cases sc with
        | var y =>
          simp only [List.contains_iff_mem] at h4
          obtain ⟨l, rfl⟩ := (inv_lookup hE (si_var_e h1)).1 h4
          rw [h3] at hw
          exact ci_ctor_list hc w hw
        | _ => simp at h4
    refine ⟨hlv, fun t ht => ?_⟩
    rcases hB _ ht with h | h
    · simp at h
    · exact stable_val h hlv
  | match_dflt _ _ _ _ _ ih2 =>
    intro hE hok
    exact inv_trim _ (ih2 hE ((ci_match_ok hok).2 _ rfl))
  | loop _ ih => intro hE hok; exact ih hE hok
  | cont => intro hE _; exact hE
  | ret => intro _ _; trivial
  | bnil => intro hE _; exact hE
  | bnext _ _ ih1 ih2 =>
    intro hE hok
    simp only [invOkB, Bool.and_eq_true] at hok
    exact ih2 (ih1 hE hok.1) hok.2
  | bstop _ _ ih =>
    intro hE hok
    simp only [invOkB, Bool.and_eq_true] at hok
    exact ih hE hok.1
  | lp_ret => intro _ _; trivial
  | @lp_next E0 _ _ _ _ _ ht _ ih1 ih2 =>
    intro hE hok
    apply ih2 _ hok
    have := inv_trim E0 (ih1 hE hok)
    rcases ht with ht | ht <;> rw [ht] at this <;> exact this

/-! ## Self calls and their arguments -/

mutual
/-- Every self call in an expression passes `P`. -/
def callsOkE (P : List Expr → Bool) (f : Lean.Name) : Expr → Bool
  | .call g as => (g != f || P as) && callsOkEs P f as
  | .prim _ as => callsOkEs P f as
  | .apply g as => callsOkE P f g && callsOkEs P f as
  | .field e _ => callsOkE P f e
  | .construct _ _ as => callsOkFs P f as
  | _ => true

def callsOkEs (P : List Expr → Bool) (f : Lean.Name) : List Expr → Bool
  | [] => true
  | a :: as => callsOkE P f a && callsOkEs P f as

def callsOkFs (P : List Expr → Bool) (f : Lean.Name) : List (String × Expr) → Bool
  | [] => true
  | (_, a) :: as => callsOkE P f a && callsOkFs P f as
end

mutual
def callsOkB (P : List Expr → Bool) (f : Lean.Name) : List Stmt → Bool
  | [] => true
  | s :: r => callsOkS P f s && callsOkB P f r

def callsOkS (P : List Expr → Bool) (f : Lean.Name) : Stmt → Bool
  | .let_ _ _ e | .var_ _ _ e | .return_ e => callsOkE P f e
  | .assign ts => callsOkFs P f ts
  | .if_ c t e => callsOkE P f c && callsOkB P f t && callsOkB P f e
  | .match_ sc _ arms d => callsOkE P f sc && callsOkArms P f arms &&
      (match d with | some b => callsOkB P f b | none => true)
  | .loop b => callsOkB P f b
  | _ => true

def callsOkArms (P : List Expr → Bool) (f : Lean.Name) : List Arm → Bool
  | [] => true
  | .mk _ _ b :: arms => callsOkB P f b && callsOkArms P f arms
end

mutual
theorem ci_hole_e (P : List Expr → Bool) (f : Lean.Name) (rv : String) : ∀ (e e' : Expr)
    (args : List Expr), holeSelf f rv e = (e', some args) → callsOkE P f e = true → P args = true
  | .call g as, e', args, h, hc => by
    simp only [callsOkE, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hc
    by_cases hg : g = f
    · subst hg
      simp only [holeSelf, beq_self_eq_true, ite_true, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact hc.1.resolve_left (fun h => h rfl)
    · have hb : (g == f) = false := beq_false_of_ne hg
      cases hh : holesOf f rv as with
      | mk as' found =>
        simp only [holeSelf, hb, Bool.false_eq_true, ite_false, hh, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact ci_hole_es P f rv as as' args hh hc.2
  | .prim op as, e', args, h, hc => by
    cases hh : holesOf f rv as with
    | mk as' found =>
      simp only [holeSelf, hh, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ci_hole_es P f rv as as' args hh hc
  | .apply g as, e', args, h, hc => by
    simp only [callsOkE, Bool.and_eq_true] at hc
    cases hg : holeSelf f rv g with
    | mk g' f1 =>
      cases hh : holesOf f rv as with
      | mk as' f2 =>
        simp only [holeSelf, hg, hh, Prod.mk.injEq] at h
        obtain ⟨_, h2⟩ := h
        cases f1 with
        | some a1 =>
          have e1 : (some a1 <|> f2) = some a1 := rfl
          rw [e1] at h2; cases h2
          exact ci_hole_e P f rv g g' _ hg hc.1
        | none =>
          have e1 : (none <|> f2) = f2 := rfl
          rw [e1] at h2; subst h2
          exact ci_hole_es P f rv as as' args hh hc.2
  | .field e0 x, e', args, h, hc => by
    cases hh : holeSelf f rv e0 with
    | mk e1 found =>
      simp only [holeSelf, hh, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ci_hole_e P f rv e0 e1 args hh hc
  | .construct t c as, e', args, h, hc => by
    cases hh : holeFields f rv as with
    | mk as' found =>
      simp only [holeSelf, hh, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ci_hole_fs P f rv as as' args hh hc
  | .var n, _, _, h, _ => by
    have e1 : holeSelf f rv (.var n) = (.var n, none) := rfl
    rw [e1] at h; cases h
  | .lit l, _, _, h, _ => by
    have e1 : holeSelf f rv (.lit l) = (.lit l, none) := rfl
    rw [e1] at h; cases h
  | .lambda a b c, _, _, h, _ => by
    have e1 : holeSelf f rv (.lambda a b c) = (.lambda a b c, none) := rfl
    rw [e1] at h; cases h

theorem ci_hole_es (P : List Expr → Bool) (f : Lean.Name) (rv : String) : ∀ (as as' : List Expr)
    (args : List Expr), holesOf f rv as = (as', some args) → callsOkEs P f as = true → P args = true
  | [], _, _, h, _ => by simp [holesOf] at h
  | e :: as, as', args, h, hc => by
    simp only [callsOkEs, Bool.and_eq_true] at hc
    cases he : holeSelf f rv e with
    | mk e1 found =>
      cases found with
      | some a0 =>
        simp only [holesOf, he, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact ci_hole_e P f rv e e1 a0 he hc.1
      | none =>
        cases hh : holesOf f rv as with
        | mk as2 f2 =>
          simp only [holesOf, he, hh, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          exact ci_hole_es P f rv as as2 args hh hc.2

theorem ci_hole_fs (P : List Expr → Bool) (f : Lean.Name) (rv : String) :
    ∀ (as as' : List (String × Expr)) (args : List Expr),
      holeFields f rv as = (as', some args) → callsOkFs P f as = true → P args = true
  | [], _, _, h, _ => by simp [holeFields] at h
  | (n, e) :: as, as', args, h, hc => by
    simp only [callsOkFs, Bool.and_eq_true] at hc
    cases he : holeSelf f rv e with
    | mk e1 found =>
      cases found with
      | some a0 =>
        simp only [holeFields, he, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact ci_hole_e P f rv e e1 a0 he hc.1
      | none =>
        cases hh : holeFields f rv as with
        | mk as2 f2 =>
          simp only [holeFields, he, hh, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          exact ci_hole_fs P f rv as as2 args hh hc.2
end

/-- The self call of a site passes `P`. -/
theorem ci_site_args {P : List Expr → Bool} {f : Lean.Name} {s : Stmt} {e e' : Expr}
    {rebuild : Expr → Stmt} {rv : String} {args : List Expr}
    (hse : siteExpr? f s = some (e, rebuild)) (hh : holeSelf f rv e = (e', some args))
    (hc : callsOkS P f s = true) : P args = true := by
  obtain ⟨_, hshape⟩ := sa_site_shape hse
  refine ci_hole_e P f rv e e' args hh ?_
  rcases hshape with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
    simpa [callsOkS, callsOkFs] using hc

/-- An argument for parameter `p` of type `t` that the call's coercion leaves alone. -/
def argOk (LV : List String) (SL : List (String × Ty)) (p : String) (t : Ty) (e : Expr) : Bool :=
  (coerceIdTy t ||
    (match e with | .var y => SL.any (fun q => q.1 == y && cls q.2 == cls t) | _ => false) ||
    (isListTy t && listy LV e)) &&
  (!LV.contains p || listy LV e)

def argsOk (ps : List (String × Ty)) (LV : List String) (SL : List (String × Ty))
    (as : List Expr) : Bool :=
  as.length == ps.length && (ps.zip as).all (fun q => argOk LV SL q.1.1 q.1.2 q.2)

/-- The values of arguments that pass `argsOk`: their parameters' coercions leave them alone,
and those for parameters of `LV` are lists. -/
theorem args_sem {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop} {E : Env}
    (hE : Inv LV SL E) : ∀ (ps : List (String × Ty)) (as : List Expr) (vs : List Val),
    argsOk ps LV SL as = true → ExS lay fd C (.l E as) (.vs vs) →
    ∀ (j : Nat) (pt : String × Ty) (v : Val), ps[j]? = some pt → vs[j]? = some v →
      coerce pt.2 v = v ∧ (pt.1 ∈ LV → ∃ xs, v = .list xs)
  | [], _, _, _, _, j, _, _, hp, _ => by simp at hp
  | _ :: _, [], _, ha, _, _, _, _, _, _ => by simp [argsOk] at ha
  | (p, t) :: ps, e :: as, vs, ha, hx, j, pt, v, hp, hv => by
    obtain ⟨x, xs, rfl, h1, h2⟩ := ci_lcons_inv hx
    simp only [argsOk, List.length_cons, beq_iff_eq, Nat.add_right_cancel_iff, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true] at ha
    cases j with
    | succ j =>
      simp only [List.getElem?_cons_succ] at hp hv
      exact args_sem hE ps as xs (by simp [argsOk, ha.1, ha.2.2]) h2 j pt v hp hv
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hv
      subst hp hv
      have hok := ha.2.1
      simp only [argOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
      obtain ⟨hA, hB⟩ := hok
      have hlv : p ∈ LV → ∃ xs, x = .list xs := by
        intro hn
        rcases hB with h | h
        · rw [List.contains_iff_mem.mpr hn] at h; cases h
        · exact inv_listy h1 hE h
      refine ⟨?_, hlv⟩
      rcases hA with (h | h) | h
      · exact coerceIdTy_eq h x
      · cases e with
        | var y =>
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨y', t'⟩, hm, rfl, hc⟩ := h
          rw [← cls_coerce hc]
          exact (inv_lookup hE (si_var_e h1)).2 t' hm
        | _ => exact Bool.noConfusion h
      · obtain ⟨xs, rfl⟩ := inv_listy h1 hE h.2
        exact coerce_list_list h.1 xs


/-! ## For the simulation -/

/-- The names the analysis tracks. -/
structure CoeK where
  LV : List String
  SL : List (String × Ty)

/-- What every environment of the original satisfies. -/
def EnvOK (K : CoeK) (E : Env) : Prop := EnvDD E ∧ Inv K.LV K.SL E

theorem inv_arm {lay : Layouts} {fd : FnDecl} {C : List Val → Val → Prop} {E E' : Env} {sc : Expr}
    {v : Val} {c : String} {fs : List (String × Val)} {binds : List (String × String)}
    (hE : Inv LV SL E) (h1 : ExS lay fd C (.e E sc) (.v v)) (hc : ctorOf v = pure (c, fs))
    (ha : armOk LV SL sc binds = true) (hb : bindArms fs binds E = some E') : Inv LV SL E' := by
  refine inv_bindArms fs binds hE (fun b hbm w hw => ?_) hb
  simp only [armOk, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at ha
  obtain ⟨hA, hB⟩ := ha b hbm
  have hlv : b.2 ∈ LV → ∃ xs, w = .list xs := by
    intro hn
    rcases hA with h | ⟨h3, h4⟩
    · rw [List.contains_iff_mem.mpr hn] at h; cases h
    · cases sc with
      | var y =>
        simp only [List.contains_iff_mem] at h4
        obtain ⟨l, rfl⟩ := (inv_lookup hE (si_var_e h1)).1 h4
        rw [h3] at hw
        exact ci_ctor_list hc w hw
      | _ => simp at h4
  refine ⟨hlv, fun t ht => ?_⟩
  rcases hB _ ht with h | h
  · simp at h
  · exact stable_val h hlv

theorem inv_bindParams : ∀ (ps : List (String × Ty)) (vs : List Val),
    (∀ pt ∈ ps, ∀ t, (pt.1, t) ∈ SL → cls t = cls pt.2 ∨ stableAt LV t pt.1 = true) →
    (∀ (j : Nat) (pt : String × Ty) (v : Val), ps[j]? = some pt → vs[j]? = some v → pt.1 ∈ LV →
      ∃ xs, coerce pt.2 v = .list xs) →
    Inv LV SL (bindParams ps vs)
  | [], _, _, _ => by intro p hp; simp [bindParams] at hp
  | _ :: _, [], _, _ => by intro p hp; simp [bindParams] at hp
  | (n, t) :: ps, v :: vs, hS, hL => by
    have e : bindParams ((n, t) :: ps) (v :: vs) = (n, coerce t v) :: bindParams ps vs := rfl
    rw [e]
    have hlv : n ∈ LV → ∃ xs, coerce t v = .list xs := hL 0 (n, t) v rfl rfl
    refine inv_cons (inv_bindParams ps vs (fun pt hpt => hS pt (List.mem_cons_of_mem _ hpt))
      (fun j pt w hp hw => hL (j + 1) pt w hp hw)) hlv (fun t' ht' => ?_)
    rcases hS (n, t) List.mem_cons_self t' ht' with h | h
    · rw [cls_coerce h]; exact coerce_idem t v
    · exact stable_val h hlv

theorem ci_match_calls {P : List Expr → Bool} {f : Lean.Name} {sc : Expr} {ty : Ty} {arms : List Arm}
    {d : Option (List Stmt)} (h : callsOkS P f (.match_ sc ty arms d) = true) :
    callsOkE P f sc = true ∧ callsOkArms P f arms = true ∧ ∀ b, d = some b → callsOkB P f b = true := by
  cases d with
  | none =>
    have h' : callsOkE P f sc = true ∧ callsOkArms P f arms = true := by simpa [callsOkS] using h
    exact ⟨h'.1, h'.2, fun _ h => by cases h⟩
  | some b =>
    have h' : (callsOkE P f sc = true ∧ callsOkArms P f arms = true) ∧ callsOkB P f b = true := by
      simpa [callsOkS] using h
    exact ⟨h'.1.1, h'.1.2, fun b' hb => by cases hb; exact h'.2⟩

theorem ci_arm_calls {P : List Expr → Bool} {f : Lean.Name} {c c' : String}
    {bs : List (String × String)} {b : List Stmt} :
    ∀ {arms : List Arm}, callsOkArms P f arms = true → findArm arms c = some (.mk c' bs b) →
      callsOkB P f b = true
  | [], _, h => by simp [findArm] at h
  | .mk k bs0 b0 :: arms, hl, hf => by
    simp only [callsOkArms, Bool.and_eq_true] at hl
    simp only [findArm, List.find?_cons] at hf
    split at hf
    · cases hf; exact hl.1
    · exact ci_arm_calls hl.2 hf

end

end Correctness.Passes.UR
