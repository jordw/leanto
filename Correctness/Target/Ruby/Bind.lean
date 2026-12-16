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

/-! ## Calls: the IR binds the result at the function's type -/

section calls
open Correctness.Eval
variable {p : Program} {s s' : EvalState} {v : Val}

theorem runBodyD_stable {d : Nat} {env : Env} {ret : Ty} {body : List Stmt}
    (h : runM (runBodyD d env ret body) p s = .ok (v, s')) : Stable ret v := by
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [runBodyD, depthExhausted] using h)).elim
  | succ d =>
    simp only [runBodyD] at h
    obtain ⟨fl, s1, -, h⟩ := runM_bind_inv _ _ _ _ _ _ h
    cases fl with
    | ret w => obtain ⟨rfl, -⟩ := runM_pure_ok' h; exact stable_coerce _ _
    | next _ => exact (runM_failWith_ne h).elim
    | cont _ => exact (runM_failWith_ne h).elim

theorem callFnD_stable {d : Nat} {dec : FnDecl} {vs : List Val}
    (h : runM (callFnD d dec vs) p s = .ok (v, s')) : Stable dec.ret v := by
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [callFnD, depthExhausted] using h)).elim
  | succ d =>
    simp only [callFnD] at h
    obtain ⟨u, s1, -, h⟩ := runM_bind_inv _ _ _ _ _ _ h
    have key : ∀ s2, runM (tryCatch (runBodyD d (List.map (fun x => (x.1.fst, coerce x.1.snd x.snd))
        (dec.params.zip vs)) dec.ret dec.body) fun e =>
          throw { kind := e.kind, msg := e.msg, path := e.path ++ [dec.name.toString] }) p s2 =
          .ok (v, s') → Stable dec.ret v := by
      intro s2 h
      cases hx : runM (runBodyD d (List.map (fun x => (x.1.fst, coerce x.1.snd x.snd))
          (dec.params.zip vs)) dec.ret dec.body) p s2 with
      | ok r =>
        rw [runM_try_ok _ _ p s2 r hx] at h
        rw [h] at hx
        exact runBodyD_stable hx
      | error e =>
        rw [runM_try_error _ _ p s2 e hx] at h
        exact (runM_throw_ne h).elim
    split at h
    · obtain ⟨u, s2, -, h⟩ := runM_bind_inv _ _ _ _ _ _ h
      exact (runM_failWith_ne (by assumption)).elim
    · exact key _ h

theorem runM_read_bind {α : Type} {k : Program → EvalM α} {r' : Res α} :
    runM (read >>= k) p s = r' → runM (k p) p s = r' := fun h => h

end calls

/-! ## `stableR` and `seqR` are sound -/

theorem stableR_strip (sig : Name → Option Ty) (Γ : TGam) (t : Ty) :
    ∀ r, stableR sig Γ t r = stableR sig Γ t (stripR r)
  | .coerce _ _ r => by rw [stableR, stripR]; exact stableR_strip sig Γ t r
  | .var .. | .lit .. | .call .. | .prim .. | .field .. | .construct .. | .lam .. | .apply .. => rfl

theorem seqR_strip : ∀ r, seqR r = seqR (stripR r)
  | .coerce _ _ r => by rw [seqR, stripR]; exact seqR_strip r
  | .var .. | .lit .. | .call .. | .prim .. | .field .. | .construct .. | .lam .. | .apply .. => rfl

theorem chkE_strip' : ∀ (r : RExpr) (e : Expr), chkE r e = true → chkE (stripR r) e = true
  | .coerce _ _ r, e, h => chkE_strip' r e (by simpa [chkE] using h)
  | .var .., _, h | .lit .., _, h | .call .., _, h | .prim .., _, h | .field .., _, h
  | .construct .., _, h | .lam .., _, h | .apply .., _, h => h

def NoCoerce : RExpr → Prop
  | .coerce .. => False
  | _ => True

theorem stripR_nocoerce : ∀ r, NoCoerce (stripR r)
  | .coerce _ _ e => stripR_nocoerce e
  | .var .. | .lit .. | .call .. | .prim .. | .field .. | .construct .. | .lam .. | .apply .. => trivial

/-- A successful `mapM`: each value is what the function gives of its element, from some state. -/
theorem mapM_ok_FA {α β : Type} {f : α → EvalM β} {p : Program} :
    ∀ {xs : List α} {vs : List β} {s s' : EvalState}, runM (xs.mapM f) p s = .ok (vs, s') →
      Rust.FA (fun x v => ∃ s1 s2, runM (f x) p s1 = .ok (v, s2)) xs vs
  | [], vs, s, s', h => by
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := Correctness.Eval.runM_pure_ok' h
    exact .nil
  | x :: xs, vs, s, s', h => by
    simp only [List.mapM_cons] at h
    obtain ⟨v, s1, hv, h⟩ := Correctness.Eval.runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨ws, s2, hws, h⟩ := Correctness.Eval.runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨rfl, -⟩ := Correctness.Eval.runM_pure_ok' h
    exact .cons ⟨_, _, hv⟩ (mapM_ok_FA hws)

theorem chkEs_FA' : ∀ (rs : List RExpr) (es : List Expr), chkEs rs es = true →
    Rust.FA (fun r e => chkE r e = true) rs es
  | [], [], _ => .nil
  | r :: rs, e :: es, h => by
    simp only [chkEs, Bool.and_eq_true] at h
    exact .cons h.1 (chkEs_FA' rs es h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [chkEs] at h

theorem not_stable_list_arr {t : Ty} (ht : tyCls t = (2, 0)) {xs : List Val} : ¬ Stable t (.list xs) := by
  unfold Stable; rw [coerce_eq_C, ht]; simp [coerceC]

theorem not_stable_arr_list {t : Ty} (ht : tyCls t = (1, 0)) {xs : Array Val} : ¬ Stable t (.array xs) := by
  unfold Stable; rw [coerce_eq_C, ht]; simp [coerceC]

/-- The evaluation of a primitive's operands, from the IR's `evalExprD`. -/
theorem ir_prim_ops {d : Nat} {env : Env} {op : Prim} {bs : List Expr} {p : Program} {s s' : EvalState}
    {v : Val} (h1 : op ≠ .bool_and) (h2 : op ≠ .bool_or)
    (h : runM (evalExprD (d + 1) env (.prim op bs)) p s = .ok (v, s')) :
    ∃ vs s1 s2, Rust.FA (fun e w => ∃ s1 s2, runM (evalExprD d env e) p s1 = .ok (w, s2)) bs vs ∧
      runM (evalPrimArms (applyValD d) op vs) p s1 = .ok (v, s2) := by
  rw [Correctness.Target.TS.evalExprD_prim_gen h1 h2] at h
  obtain ⟨vs, s1, hm, h⟩ := Correctness.Eval.runM_bind_inv _ _ _ _ _ _ h
  exact ⟨vs, s1, s', mapM_ok_FA hm, Correctness.Eval.evalPrim_ok _ _ _ _ _ _ _ h⟩

theorem FA_nil_inv {α β : Type} {r : α → β → Prop} {bs : List β} (h : Rust.FA r [] bs) : bs = [] := by
  cases h; rfl

theorem FA_one_inv {α β : Type} {r : α → β → Prop} {a : α} {bs : List β} (h : Rust.FA r [a] bs) :
    ∃ b, bs = [b] ∧ r a b := by
  cases h with | cons h1 h2 => cases h2; exact ⟨_, rfl, h1⟩

theorem FA_two_inv {α β : Type} {r : α → β → Prop} {a a' : α} {bs : List β} (h : Rust.FA r [a, a'] bs) :
    ∃ b b', bs = [b, b'] ∧ r a b ∧ r a' b' := by
  cases h with | cons h1 h2 => cases h2 with | cons h3 h4 => cases h4; exact ⟨_, _, rfl, h1, h3⟩

theorem FA_three_inv {α β : Type} {r : α → β → Prop} {a a' a'' : α} {bs : List β}
    (h : Rust.FA r [a, a', a''] bs) : ∃ b b' b'', bs = [b, b', b''] ∧ r a b ∧ r a' b' ∧ r a'' b'' := by
  cases h with | cons h1 h2 => cases h2 with | cons h3 h4 => cases h4 with
    | cons h5 h6 => cases h6; exact ⟨_, _, _, rfl, h1, h3, h5⟩

theorem FA_trans {α β γ : Type} {r : α → β → Prop} {q : β → γ → Prop} :
    ∀ {as : List α} {bs : List β} {cs : List γ}, Rust.FA r as bs → Rust.FA q bs cs →
      Rust.FA (fun a c => ∃ b, r a b ∧ q b c) as cs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 h2, .cons h3 h4 => .cons ⟨_, h1, h3⟩ (FA_trans h2 h4)

/-- **What `stableR` accepts is stable**: in an environment whose `Γ` locals are stable at
their types, the IR value of an expression `stableR` accepts at `t` is stable at `t`. -/
theorem stableR_sound {p : Program} {Γ : TGam} {t : Ty} :
    ∀ (d : Nat) {env : Env} {r : RExpr} {e : Expr} {v : Val} {s s' : EvalState}, EnvT Γ env →
      chkE r e = true → stableR (progSig p) Γ t r = true →
      runM (evalExprD d env e) p s = .ok (v, s') → Stable t v
  | 0, env, r, e, v, s, s', _, _, _, h =>
    (Correctness.Eval.runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
  | d + 1, env, r, e, v, s, s', hT, hc, hs, h => by
    rw [stableR_strip] at hs
    have hc' := chkE_strip' r e hc
    have hnd := stripR_nocoerce r
    generalize stripR r = r' at hc' hs hnd
    by_cases h0 : tyCls t = (0, 0)
    · exact coerce_none h0 v
    have h0' : (tyCls t == (0, 0)) = false := by simpa using h0
    cases r' with
    | coerce => exact hnd.elim
    | var x id =>
      cases e <;> simp [chkE] at hc'
      subst hc'
      simp only [stableR, h0', Bool.false_or] at hs
      have hl := Correctness.Target.TS.ir_var_inv h
      cases hg : Γ.lookup x with
      | none => simp [hg] at hs
      | some t' =>
        simp only [hg, beq_iff_eq] at hs
        exact (hT x v (lookup_mem hl) t' hg).cls hs
    | lit l txt pr =>
      cases e <;> simp [chkE] at hc'
      have := Rust.litEq_eq _ _ hc'; subst this
      simp only [evalExprD] at h
      obtain ⟨rfl, -⟩ := Correctness.Eval.runM_pure_ok' h
      simp only [stableR, h0', Bool.false_or] at hs
      cases l with
      | nat n =>
        simp only [litStab, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
        unfold Stable; rw [coerce_eq_C]
        rcases hk : tyCls t with ⟨_ | _ | _ | _ | _ | k, b⟩ <;> simp_all [coerceC, litVal]
      | _ => exact stable_notNum (by simp [NotNum, litVal]) (by simp [IsList, litVal]) (by simp [IsArr, litVal])
    | call f id args =>
      cases e <;> simp [chkE] at hc'
      rename_i g bs
      obtain ⟨rfl, -⟩ := hc'
      simp only [stableR, h0', Bool.false_or] at hs
      cases hsig : progSig p f with
      | none => simp [hsig] at hs
      | some rt =>
        simp only [hsig, beq_iff_eq] at hs
        simp only [progSig, Option.map_eq_some_iff] at hsig
        obtain ⟨dec, hdec, rfl⟩ := hsig
        simp only [evalExprD] at h
        obtain ⟨vs, s1, -, h⟩ := Correctness.Eval.runM_bind_inv _ _ _ _ _ _ h
        have h := runM_read_bind h
        simp only [hdec] at h
        exact (callFnD_stable h).cls hs
    | prim op form args =>
      cases e <;> simp [chkE] at hc'
      rename_i op' bs
      obtain ⟨rfl, hcs⟩ := hc'
      have hfa := chkEs_FA' _ _ hcs
      unfold stableR at hs
      simp only [h0', Bool.false_or] at hs
      split at hs <;> (try simp at hs) <;> rename_i heq <;> cases heq
      · -- list_nil
        obtain ⟨vs, s1, s2, hvs, ha⟩ := ir_prim_ops (by decide) (by decide) h
        cases FA_nil_inv hfa; cases FA_nil_inv hvs
        exact stable_list hs (arms_list_nil' ha)
      · -- list_drop
        obtain ⟨vs, s1, s2, hvs, ha⟩ := ir_prim_ops (by decide) (by decide) h
        obtain ⟨b1, b2, rfl, -, -⟩ := FA_two_inv hfa
        obtain ⟨w1, w2, rfl, -, -⟩ := FA_two_inv hvs
        exact stable_list hs (arms_list_drop ha)
      · -- list_range
        obtain ⟨vs, s1, s2, hvs, ha⟩ := ir_prim_ops (by decide) (by decide) h
        obtain ⟨b1, rfl, -⟩ := FA_one_inv hfa
        obtain ⟨w1, rfl, -⟩ := FA_one_inv hvs
        exact stable_list hs (arms_list_range ha)
      · -- list_replicate
        obtain ⟨vs, s1, s2, hvs, ha⟩ := ir_prim_ops (by decide) (by decide) h
        obtain ⟨b1, b2, rfl, -, -⟩ := FA_two_inv hfa
        obtain ⟨w1, w2, rfl, -, -⟩ := FA_two_inv hvs
        exact stable_list hs (arms_list_replicate ha)
      · -- array_empty
        obtain ⟨vs, s1, s2, hvs, ha⟩ := ir_prim_ops (by decide) (by decide) h
        cases FA_nil_inv hfa; cases FA_nil_inv hvs
        exact stable_arr hs (arms_array_empty' ha)
      · -- array_push
        obtain ⟨vs, s1, s2, hvs, ha⟩ := ir_prim_ops (by decide) (by decide) h
        obtain ⟨b1, b2, rfl, -, -⟩ := FA_two_inv hfa
        obtain ⟨w1, w2, rfl, -, -⟩ := FA_two_inv hvs
        exact stable_arr hs (arms_array_push ha)
      · -- list_cons
        rename_i hd tl
        obtain ⟨vs, s1, s2, hvs, ha⟩ := ir_prim_ops (by decide) (by decide) h
        obtain ⟨b1, b2, rfl, -, hb2⟩ := FA_two_inv hfa
        obtain ⟨w1, w2, rfl, -, ⟨s3, s4, hw2⟩⟩ := FA_two_inv hvs
        rcases arms_list_cons ha with ⟨hl, hv⟩ | ⟨hl, hv⟩
        · rcases hs with hw | hst
          · exact stable_seq_wide (by simpa using hw) (Or.inl hv)
          · have := stableR_sound d hT hb2 hst hw2
            obtain ⟨xs, rfl⟩ := hl
            refine stable_list ?_ hv
            intro h2; exact not_stable_list_arr h2 this
        · rcases hs with hw | hst
          · exact stable_seq_wide (by simpa using hw) (Or.inr hv)
          · have := stableR_sound d hT hb2 hst hw2
            obtain ⟨xs, rfl⟩ := hl
            refine stable_arr ?_ hv
            intro h2; exact not_stable_arr_list h2 this
      · -- panic_unless
        rename_i a b c
        obtain ⟨vs, s1, s2, hvs, ha⟩ := ir_prim_ops (by decide) (by decide) h
        obtain ⟨b1, b2, b3, rfl, -, -, hb3⟩ := FA_three_inv hfa
        obtain ⟨w1, w2, w3, rfl, -, -, ⟨s3, s4, hw3⟩⟩ := FA_three_inv hvs
        rw [arms_panic_unless ha]
        exact stableR_sound d hT hb3 hs hw3
      · -- uint
        obtain ⟨vs, s1, s2, hvs, ha⟩ := ir_prim_ops (by simp) (by simp) h
        exact arms_uint_stable (by simpa using hs) ha
      · -- sint
        obtain ⟨vs, s1, s2, hvs, ha⟩ := ir_prim_ops (by simp) (by simp) h
        exact arms_sint_stable (by simp_all) (by simp_all) ha
    | field => simp [stableR, h0'] at hs
    | construct => simp [stableR, h0'] at hs
    | lam => simp [stableR, h0'] at hs
    | apply => simp [stableR, h0'] at hs

theorem arms_array_to_list {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {a v : Val}
    (hr : runM (evalPrimArms ap .array_to_list [a]) p s = .ok (v, s')) : IsList v ∨ IsArr v := by
  unfold evalPrimArms at hr; dsimp only at hr
  cases a <;> simp only at hr <;> first
    | exact (Correctness.Eval.runM_failWith_ne hr).elim
    | (obtain ⟨rfl, -⟩ := Correctness.Eval.runM_pure_ok' hr; first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)

/-- **What `seqR` accepts is a sequence** (so `Rt.as_array` of it is the IR's binding). -/
theorem seqR_sound {p : Program} :
    ∀ {d : Nat} {env : Env} {r : RExpr} {e : Expr} {v : Val} {s s' : EvalState},
      chkE r e = true → seqR r = true → runM (evalExprD d env e) p s = .ok (v, s') → IsList v ∨ IsArr v
  | 0, env, r, e, v, s, s', _, _, h =>
    (Correctness.Eval.runM_failWith_ne (by simpa [evalExprD, depthExhausted] using h)).elim
  | d + 1, env, r, e, v, s, s', hc, hs, h => by
    rw [seqR_strip] at hs
    have hc' := chkE_strip' r e hc
    have hnd := stripR_nocoerce r
    generalize stripR r = r' at hc' hs hnd
    cases r' with
    | coerce => exact hnd.elim
    | prim op form args =>
      cases e <;> simp [chkE] at hc'
      rename_i op' bs
      obtain ⟨rfl, hcs⟩ := hc'
      have hfa := chkEs_FA' _ _ hcs
      unfold seqR at hs
      split at hs <;> (try simp at hs) <;> rename_i heq <;> cases heq <;>
        obtain ⟨vs, s1, s2, hvs, ha⟩ := ir_prim_ops (by decide) (by decide) h
      · cases FA_nil_inv hfa; cases FA_nil_inv hvs; exact Or.inl (arms_list_nil' ha)
      · obtain ⟨b1, b2, rfl, -, -⟩ := FA_two_inv hfa
        obtain ⟨w1, w2, rfl, -, -⟩ := FA_two_inv hvs
        rcases arms_list_cons ha with ⟨-, hv⟩ | ⟨-, hv⟩
        · exact Or.inl hv
        · exact Or.inr hv
      · obtain ⟨b1, b2, rfl, -, -⟩ := FA_two_inv hfa
        obtain ⟨w1, w2, rfl, -, -⟩ := FA_two_inv hvs
        exact Or.inl (arms_list_drop ha)
      · obtain ⟨b1, rfl, -⟩ := FA_one_inv hfa
        obtain ⟨w1, rfl, -⟩ := FA_one_inv hvs
        exact Or.inl (arms_list_range ha)
      · obtain ⟨b1, b2, rfl, -, -⟩ := FA_two_inv hfa
        obtain ⟨w1, w2, rfl, -, -⟩ := FA_two_inv hvs
        exact Or.inl (arms_list_replicate ha)
      · cases FA_nil_inv hfa; cases FA_nil_inv hvs; exact Or.inr (arms_array_empty' ha)
      · obtain ⟨b1, b2, rfl, -, -⟩ := FA_two_inv hfa
        obtain ⟨w1, w2, rfl, -, -⟩ := FA_two_inv hvs
        exact Or.inr (arms_array_push ha)
      · obtain ⟨b1, rfl, -⟩ := FA_one_inv hfa
        obtain ⟨w1, rfl, -⟩ := FA_one_inv hvs
        exact arms_array_to_list ha
    | var => simp [seqR] at hs
    | lit => simp [seqR] at hs
    | call => simp [seqR] at hs
    | field => simp [seqR] at hs
    | construct => simp [seqR] at hs
    | lam => simp [seqR] at hs
    | apply => simp [seqR] at hs

end Correctness.Target.Ruby
