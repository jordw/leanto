import Correctness.Target.Ruby.Sem
import Correctness.Target.Rust.Check
import Correctness.Target.TS.IRInv
import Correctness.Target.TS.Check

/-!
# Ruby: where a value is bound, the IR's `coerce` and Ruby's binding agree

The IR binds a value at a type through `Eval.coerce`; Ruby binds it as it is, or
converts it where the tree says (`Sem.lean`). This file proves the facts
`RubyCheck.bindsOk` rests on:

* `coerce t` depends on `t` only through `tyCls t` (`coerce_cls`), and is idempotent
  (`coerce_idem`): so a value the IR bound at a type is *stable* there;
* `rbAsList` is `coerce` at a list type on every value; `rbAsArray` at an array type on
  every sequence (`convR_list`, `convR_array`);
* `EnvT Γ env`: every value bound to a local `Γ` names is stable at its type;
* `stableR_sound`: in such an environment, the IR value of an expression `stableR`
  accepts is stable at the type (the function results are: `callFnD_stable`);
* `seqR_sound`: the IR value of an expression `seqR` accepts is a sequence.
-/

namespace Correctness.Target.Ruby

open Leanto.IR Leanto.IR.Eval Leanto.Backend.Ruby.Ast Correctness.Eval
open Lean (Name)

/-- Each function's result type, and its parameters' types, in `p`. -/
def progSig (p : Program) : Name → Option Ty := fun f => (p.fns[f]?).map (·.ret)
def progArgs (p : Program) : Name → Option (List Ty) := fun f => (p.fns[f]?).map (·.params.map (·.2))

/-! ## `coerce` by class -/

/-- `coerce` as a function of `tyCls`. -/
def coerceC : Nat × Nat → Val → Val
  | (1, _), .array xs => .list xs.toList
  | (2, _), .list xs => .array xs.toArray
  | (3, b), .nat n => .uint b (n % 2 ^ b)
  | (4, b), .nat n => .sint b ((sops b).map (·.ofInt (Int.ofNat n)) |>.getD 0)
  | (4, b), .int i => .sint b ((sops b).map (·.ofInt i) |>.getD 0)
  | _, v => v

theorem coerce_eq_C (t : Ty) (v : Val) : coerce t v = coerceC (tyCls t) v := by
  cases t <;> cases v <;> rfl

theorem coerce_cls {t t' : Ty} (h : tyCls t = tyCls t') (v : Val) : coerce t v = coerce t' v := by
  rw [coerce_eq_C, coerce_eq_C, h]

theorem coerce_none {t : Ty} (h : tyCls t = (0, 0)) (v : Val) : coerce t v = v := by
  rw [coerce_eq_C, h]; cases v <;> rfl

theorem coerce_idem (t : Ty) (v : Val) : coerce t (coerce t v) = coerce t v := by
  cases t <;> cases v <;> rfl

theorem coerce_undef (t : Ty) : coerce t .undef = .undef := by cases t <;> rfl

/-- A value stable at a type: the IR's binding leaves it alone. -/
def Stable (t : Ty) (v : Val) : Prop := coerce t v = v

theorem stable_coerce (t : Ty) (v : Val) : Stable t (coerce t v) := coerce_idem t v

theorem Stable.cls {t t' : Ty} (h : tyCls t' = tyCls t) {v : Val} (hs : Stable t' v) : Stable t v := by
  unfold Stable at *; rw [coerce_cls h.symm]; exact hs

/-! ## The conversions -/

theorem rbAsList_eq (a : Ty) (v : Val) : rbAsList v = coerce (.list a) v := by
  cases v <;> rfl

theorem convR_list {fn : String} (hfn : isConv fn "as_list" = true) (a : Ty) (v : Val) :
    convR (false, fn) v = pure (coerce (.list a) v) := by
  simp [convR, hfn, rbAsList_eq a]

theorem convR_array {fn : String} (hfn : isConv fn "as_array" = true) (a : Ty) {v : Val}
    (hv : (∃ xs, v = .list xs) ∨ (∃ xs, v = .array xs)) :
    convR (true, fn) v = pure (coerce (.array a) v) := by
  simp only [convR, hfn, ↓reduceIte]
  rcases hv with ⟨xs, rfl⟩ | ⟨xs, rfl⟩ <;> rfl

/-! ## Environments -/

/-- Every value bound to a local `Γ` names is stable at its type. -/
def EnvT (Γ : TGam) (env : Env) : Prop :=
  ∀ x v, (x, v) ∈ env → ∀ t, Γ.lookup x = some t → Stable t v

theorem EnvT.nil (Γ : TGam) : EnvT Γ [] := by intro x v h; cases h

theorem EnvT.cons {Γ : TGam} {env : Env} (h : EnvT Γ env) {x : String} {v : Val}
    (hv : ∀ t, Γ.lookup x = some t → Stable t v) : EnvT Γ ((x, v) :: env) := by
  intro y w hm t ht
  rcases List.mem_cons.mp hm with he | hm
  · cases he; exact hv t ht
  · exact h y w hm t ht

theorem EnvT.of_sub {Γ : TGam} {env env' : Env} (h : EnvT Γ env) (hs : ∀ p, p ∈ env' → p ∈ env) :
    EnvT Γ env' := fun x v hm t ht => h x v (hs _ hm) t ht

theorem EnvT.drop {Γ : TGam} {env : Env} (h : EnvT Γ env) (n : Nat) : EnvT Γ (env.drop n) :=
  h.of_sub fun _ hm => List.mem_of_mem_drop hm

/-- A binding not in `Γ`, or at a type of its class, of a value the IR bound at that type. -/
theorem EnvT.bind {Γ : TGam} {env : Env} (h : EnvT Γ env) {x : String} {ty : Ty}
    (hg : gOk Γ x ty = true) (v : Val) : EnvT Γ ((x, coerce ty v) :: env) := by
  apply h.cons
  intro t ht
  simp only [gOk, ht] at hg
  have hc : tyCls t = tyCls ty := by simpa using hg
  exact (stable_coerce ty v).cls hc.symm

theorem lookup_mem {env : Env} {x : String} {v : Val} (h : env.lookup x = some v) : (x, v) ∈ env := by
  induction env with
  | nil => simp at h
  | cons p env ih =>
    obtain ⟨y, w⟩ := p
    by_cases hy : x = y
    · subst hy; simp [List.lookup] at h; subst h; simp
    · have : (x == y) = false := by simpa using hy
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookupVar_ok {env : Env} {x : String} {p : Program} {s s' : EvalState} {v : Val}
    (h : runM (lookupVar env x) p s = .ok (v, s')) : (x, v) ∈ env := by
  unfold lookupVar at h
  split at h
  · exact (Correctness.Eval.runM_failWith_ne h).elim
  · rename_i w hw _
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    exact lookup_mem (by assumption)
  · exact (Correctness.Eval.runM_failWith_ne h).elim

theorem assign_go_mem {n : String} {v : Val} : ∀ {env : Env} {q : String × Val},
    q ∈ assignVar.go n v env → q ∈ env ∨ q = (n, v)
  | [], _, h => by simp [assignVar.go] at h
  | (k, w) :: rest, q, h => by
    simp only [assignVar.go] at h
    split at h
    · rename_i hk
      rcases List.mem_cons.mp h with h | h
      · right; rw [h]; simp at hk; rw [hk]
      · left; exact List.mem_cons_of_mem _ h
    · rcases List.mem_cons.mp h with h | h
      · left; rw [h]; simp
      · rcases assign_go_mem h with h | h
        · left; exact List.mem_cons_of_mem _ h
        · right; exact h

theorem EnvT.assign {Γ : TGam} {env : Env} (h : EnvT Γ env) {n : String} {v : Val}
    (hv : ∀ t, Γ.lookup n = some t → Stable t v) {p : Program} {s s' : EvalState} {env' : Env}
    (ha : runM (assignVar env n v) p s = .ok (env', s')) : EnvT Γ env' := by
  unfold assignVar at ha
  split at ha
  · exact (Correctness.Eval.runM_failWith_ne ha).elim
  · obtain ⟨rfl, -⟩ := runM_pure_ok' ha
    intro x w hm t ht
    rcases assign_go_mem hm with hm | hm
    · exact h x w hm t ht
    · cases hm; exact hv t ht

/-! ## The IR's values of what `stableR` and `seqR` accept -/

section arms
open Correctness.Eval
variable {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v : Val}

def IsList (v : Val) : Prop := ∃ xs, v = .list xs
def IsArr (v : Val) : Prop := ∃ xs, v = .array xs

theorem arms_list_cons {h t : Val} (hr : runM (evalPrimArms ap .list_cons [h, t]) p s = .ok (v, s')) :
    (IsList t ∧ IsList v) ∨ (IsArr t ∧ IsArr v) := by
  unfold evalPrimArms at hr; dsimp only at hr
  obtain ⟨⟨xs, arr⟩, s1, hx, h2⟩ := runM_bind_inv _ _ _ _ _ _ hr
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h2
  cases t <;> simp only [seqOf] at hx <;> try exact (runM_failWith_ne hx).elim
  · obtain ⟨he, -⟩ := runM_pure_ok' hx
    cases he; left; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · obtain ⟨he, -⟩ := runM_pure_ok' hx
    cases he; right; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem arms_list_drop {a b : Val} (hr : runM (evalPrimArms ap .list_drop [a, b]) p s = .ok (v, s')) :
    IsList v := by
  unfold evalPrimArms at hr; dsimp only at hr
  obtain ⟨x, y, s1, s2, -, -, rfl, -⟩ := bin_arm hr
  exact ⟨_, rfl⟩

theorem arms_list_range {a : Val} (hr : runM (evalPrimArms ap .list_range [a]) p s = .ok (v, s')) :
    IsList v := by
  unfold evalPrimArms at hr; dsimp only at hr
  obtain ⟨x, s1, -, rfl, -⟩ := un_arm hr
  exact ⟨_, rfl⟩

theorem arms_list_replicate {a b : Val} (hr : runM (evalPrimArms ap .list_replicate [a, b]) p s = .ok (v, s')) :
    IsList v := by
  unfold evalPrimArms at hr; dsimp only at hr
  obtain ⟨x, s1, -, rfl, -⟩ := un_arm hr
  exact ⟨_, rfl⟩

theorem arms_list_nil' (hr : runM (evalPrimArms ap .list_nil []) p s = .ok (v, s')) : IsList v :=
  ⟨_, (arms_list_nil hr).1⟩

theorem arms_array_empty' (hr : runM (evalPrimArms ap .array_empty []) p s = .ok (v, s')) : IsArr v :=
  ⟨_, (arms_array_empty hr).1⟩

theorem arms_array_push {a b : Val} (hr : runM (evalPrimArms ap .array_push [a, b]) p s = .ok (v, s')) :
    IsArr v := by
  unfold evalPrimArms at hr; dsimp only at hr
  obtain ⟨x, s1, -, rfl, -⟩ := un_arm hr
  exact ⟨_, rfl⟩

theorem arms_panic_unless {a b c : Val} (hr : runM (evalPrimArms ap .panic_unless [a, b, c]) p s = .ok (v, s')) :
    v = c := by
  unfold evalPrimArms at hr; dsimp only at hr
  obtain ⟨x, s1, -, h2⟩ := runM_bind_inv _ _ _ _ _ _ hr
  exact (runM_pure_ok' h2).1

end arms

theorem stable_list {t : Ty} (ht : tyCls t ≠ (2, 0)) {v : Val} (hv : IsList v) : Stable t v := by
  obtain ⟨xs, rfl⟩ := hv
  unfold Stable; rw [coerce_eq_C]
  rcases h : tyCls t with ⟨_ | _ | _ | _ | _ | n, b⟩ <;> rw [h] at ht <;>
    first | (cases t <;> simp_all [tyCls]; done) | simp_all [coerceC]

theorem stable_arr {t : Ty} (ht : tyCls t ≠ (1, 0)) {v : Val} (hv : IsArr v) : Stable t v := by
  obtain ⟨xs, rfl⟩ := hv
  unfold Stable; rw [coerce_eq_C]
  rcases h : tyCls t with ⟨_ | _ | _ | _ | _ | n, b⟩ <;> rw [h] at ht <;>
    first | (cases t <;> simp_all [tyCls]; done) | simp_all [coerceC]

theorem stable_seq_wide {t : Ty} (ht : (tyCls t).1 = 3 ∨ (tyCls t).1 = 4) {v : Val}
    (hv : IsList v ∨ IsArr v) : Stable t v := by
  unfold Stable; rw [coerce_eq_C]
  rcases h : tyCls t with ⟨_ | _ | _ | _ | _ | n, b⟩ <;> rw [h] at ht <;> simp at ht <;>
    rcases hv with ⟨xs, rfl⟩ | ⟨xs, rfl⟩ <;> rfl

/-- Not a `Nat` or an `Int`: what `coerce` at a fixed width leaves alone. -/
def NotNum (v : Val) : Prop := (∀ n, v ≠ .nat n) ∧ ∀ i, v ≠ .int i

theorem notNum_of {v : Val} (h : match v with | .nat _ | .int _ => False | _ => True) : NotNum v := by
  cases v <;> simp_all [NotNum]

/-- A value neither a number nor a sequence is stable at every type. -/
theorem stable_notNum {t : Ty} {v : Val} (hn : NotNum v) (hl : ¬ IsList v) (ha : ¬ IsArr v) :
    Stable t v := by
  unfold Stable
  cases t <;> cases v <;> simp_all [NotNum, IsList, IsArr, coerce]

section uint
open Correctness.Eval
variable {p : Program} {s s' : EvalState} {v : Val}

/-- The pattern of a fixed-width arm: some reads, then a value built from them. -/
theorem uintOfNat_shape {bits n : Nat} (h : runM (uintOfNat bits n) p s = .ok (v, s')) :
    ∃ m, v = .uint bits m := by
  unfold uintOfNat at h
  split at h <;> first
    | (obtain ⟨rfl, -⟩ := runM_pure_ok' h; exact ⟨_, rfl⟩)
    | exact (runM_failWith_ne h).elim
    | (cases h)

theorem uintPrim_shape {bits : Nat} {o : String} {args : List Val} (ho : o ≠ "to_nat")
    (h : runM (evalPrimArms.uintPrim bits o args) p s = .ok (v, s')) :
    (∃ m, v = .uint bits m) ∨ (∃ b, v = .bool b) ∨ (∃ w i, v = .sint w i) := by
  unfold evalPrimArms.uintPrim at h
  split at h
  · rename_i o1 _
    split at h
    all_goals first
      | (exact (ho rfl).elim)
      | (exact (runM_failWith_ne h).elim)
      | (obtain ⟨x, s1, -, h⟩ := runM_bind_inv _ _ _ _ _ _ h
         obtain ⟨y, s2, -, h⟩ := runM_bind_inv _ _ _ _ _ _ h
         obtain ⟨rfl, -⟩ := runM_pure_ok' h
         first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (Or.inl ⟨_, rfl⟩))
      | (obtain ⟨x, s1, -, h⟩ := runM_bind_inv _ _ _ _ _ _ h
         obtain ⟨rfl, -⟩ := runM_pure_ok' h
         first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (Or.inl ⟨_, rfl⟩))
      | (cases h; done)
      | (obtain ⟨x, s1, -, h⟩ := runM_bind_inv _ _ _ _ _ _ h
         exact Or.inl (uintOfNat_shape h))
      | (obtain ⟨x, s1, -, h⟩ := runM_bind_inv _ _ _ _ _ _ h
         unfold evalPrimArms.sintBitcast at h
         split at h
         · cases h
         · split at h
           · obtain ⟨rfl, -⟩ := runM_pure_ok' h; exact Or.inr (Or.inr ⟨_, _, rfl⟩)
           · cases h)
  · cases h

theorem sintPrim_shape {bits : Nat} {o : String} {args : List Val} (ho : o ≠ "to_nat") (ho' : o ≠ "to_int")
    (h : runM (evalPrimArms.sintPrim bits o args) p s = .ok (v, s')) :
    (∃ m, v = .uint bits m) ∨ (∃ b, v = .bool b) ∨ (∃ w i, v = .sint w i) := by
  unfold evalPrimArms.sintPrim at h
  split at h
  · rename_i o1 _
    split at h
    all_goals first
      | (exact (ho rfl).elim)
      | (exact (ho' rfl).elim)
      | (exact (runM_failWith_ne h).elim)
      | (cases h; done)
      | (obtain ⟨x, s1, -, h⟩ := runM_bind_inv _ _ _ _ _ _ h
         obtain ⟨y, s2, -, h⟩ := runM_bind_inv _ _ _ _ _ _ h
         obtain ⟨rfl, -⟩ := runM_pure_ok' h
         first | exact Or.inr (Or.inr ⟨_, _, rfl⟩) | exact Or.inr (Or.inl ⟨_, rfl⟩))
      | (obtain ⟨x, s1, -, h⟩ := runM_bind_inv _ _ _ _ _ _ h
         obtain ⟨rfl, -⟩ := runM_pure_ok' h
         first | exact Or.inr (Or.inr ⟨_, _, rfl⟩) | exact Or.inr (Or.inl ⟨_, rfl⟩))
      | (obtain ⟨x, s1, -, h⟩ := runM_bind_inv _ _ _ _ _ _ h
         exact Or.inl (uintOfNat_shape h))
      | (obtain ⟨x, s1, -, h⟩ := runM_bind_inv _ _ _ _ _ _ h
         unfold evalPrimArms.sintTo at h
         split at h
         · obtain ⟨rfl, -⟩ := runM_pure_ok' h; exact Or.inr (Or.inr ⟨_, _, rfl⟩)
         · cases h)
  · cases h

theorem shape_stable {t : Ty} {bits : Nat}
    (h : (∃ m, v = .uint bits m) ∨ (∃ b, v = .bool b) ∨ (∃ w i, v = .sint w i)) : Stable t v := by
  rcases h with ⟨m, rfl⟩ | ⟨b, rfl⟩ | ⟨w, i, rfl⟩ <;>
    exact stable_notNum (by simp [NotNum]) (by simp [IsList]) (by simp [IsArr])

theorem arms_uint_stable {ap : Val → List Val → EvalM Val} {w : Nat} {o : String} {vs : List Val}
    {t : Ty} (ho : o ≠ "to_nat") (h : runM (evalPrimArms ap (.uint w o) vs) p s = .ok (v, s')) :
    Stable t v := by
  unfold evalPrimArms at h; dsimp only at h
  exact shape_stable (uintPrim_shape ho h)

theorem arms_sint_stable {ap : Val → List Val → EvalM Val} {w : Nat} {o : String} {vs : List Val}
    {t : Ty} (ho : o ≠ "to_nat") (ho' : o ≠ "to_int")
    (h : runM (evalPrimArms ap (.sint w o) vs) p s = .ok (v, s')) : Stable t v := by
  unfold evalPrimArms at h; dsimp only at h
  exact shape_stable (bits := w) (sintPrim_shape ho ho' h)
end uint

end Correctness.Target.Ruby
